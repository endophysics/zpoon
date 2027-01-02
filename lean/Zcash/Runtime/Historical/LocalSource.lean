import Zcash.Runtime.Historical.LocalSourceCore
import Zcash.Runtime.Historical.LocalSourceStartup
import Zcash.Runtime.Historical.LocalSourceSigops
import Zcash.Runtime.Historical.LocalSourceTreesAgreement
import Zcash.Runtime.Historical.LocalSourceTreeFold
import Zcash.Runtime.Historical.LocalSourceRecovery
import Zcash.Runtime.Historical.LocalOriginalRows
import Zcash.Runtime.Historical.LocalOriginalGates
import Zcash.Runtime.Historical.WorkerAttempt
import Zcash.Runtime.Historical.WorkerCompletionOwnedCommitment
import Zcash.Runtime.Historical.WorkerLocalExecution
import Zcash.Validation.Historical.ExperimentalReservation

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch (Input Candidate)
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Validation.Historical.MixedBlockValidation (HeaderChecked HeaderSource Accepted PreparedSource)
open JoinSplitPlan (Ed25519Deployment)
open WorkerAuthorization

/-- Semantic validity of a complete source edge at the deployed historical
policy. Prepared data and the completion are source values whose fields are
constrained independently. No receipt, `Accepted`, materialization,
normalization, authorization-check or worker return is an input. -/
structure Transition (sdk : Ed25519Deployment) (parent : State) (input : Input)
    (scope : MixedBlockValidation.Prepared) (sprout : SproutConstruction.Result)
    (completion : Completion) (child : State) : Prop
    extends TransitionCore sdk parent input scope sprout completion child where
  recovered : WorkerCompletion.LocalSourceRecovery.OriginalOutputs scope
    completion.recovered completion.orchardRecovered completion.ironwoodRecovered
  originalRows : ∀ (phgr : PHGR.SelectedKey) (groth16 : Groth16.SelectedSproutKey),
    LocalOriginalRows.Source sdk phgr groth16 scope
  authorization : ∀ sapling : SaplingGroth16.Keys, LocalOriginalGates.Source sapling scope

/-- The receipt-free historical domain. Effective V2 and flagged versions
retain their original bytes; the actual selected policy and SDK limit the
successor rather than a new parser or a fixture-specific subset. -/
def Allowed (sdk : Ed25519Deployment) (parent : State) (input : Input) (child : State) : Prop :=
  ∃ scope sprout completion, Transition sdk parent input scope sprout completion child

/-- Drop only the concrete authorization and recovery equations when
  reusing the historical scope and successor semantics in another adapter. -/
theorem Allowed.core {sdk parent input child} (source : Allowed sdk parent input child) :
    ∃ scope sprout completion, TransitionCore sdk parent input scope sprout completion child := by
  obtain ⟨scope, sprout, completion, edge⟩ := source
  exact ⟨scope, sprout, completion, edge.toTransitionCore⟩

/-- Independently characterize exactly the original prepared state and its
canonical ordered effect fold. The exact prepare success is derived. -/
theorem Allowed.preparation {sdk parent input child} (source : Allowed sdk parent input child) :
    ∃ scope, Preparation parent input scope ∧
      MixedBlockValidation.prepare Sha256.hash Blake2b256.hash parent (cursor input) input.receivedAt = .ok scope := by
  obtain ⟨scope, _, _, edge⟩ := source
  exact ⟨scope, edge.preparation, edge.preparation.prepare⟩

/-- Public/private agreement with the literal experimental-reservation note
is separate from actual pinned historical operational format admission. -/
def ProtocolAgreement (deployment : ExperimentalReservation.Deployment) (parent : State) (input : Input) : Prop :=
  ∀ scope, Preparation parent input scope →
    ExperimentalReservation.BlockExperimentalReservationAgreement deployment scope.prepared.era
      scope.commitments.projection.block

private theorem attachmentFreeOwned {p : Plan} {trees job slot value}
    (source : Slot.Source p trees job slot) (owned : slot.localResult = some value) :
    value.receipt.saplingAuthorization = none ∧ value.receipt.saplingV4Authorization = none := by
  have found := source.2
  cases h : p.mode.owner job.kind <;> rw [h] at found
  · cases found.symm.trans owned
  · obtain ⟨tree, row, _, rowAt, eq⟩ := found
    cases Option.some.inj (owned.symm.trans eq)
    cases kind : job.kind <;> simp [LocalTrees.Result.receipt, kind] at rowAt <;>
      try (subst row; exact ⟨rfl,rfl⟩)
    cases hs : tree.history <;> simp [hs] at rowAt
    subst row
    exact ⟨rfl,rfl⟩
  all_goals
    obtain ⟨_, _, eq⟩ := found
    cases Option.some.inj (owned.symm.trans eq)
    exact ⟨rfl,rfl⟩

private theorem attachmentFree {p : Plan} {trees jobs slots rows residual}
    (source : Slots p trees jobs slots) (aligned : Aligned slots residual rows)
    (clean : ∀ row ∈ residual, row.saplingAuthorization = none ∧ row.saplingV4Authorization = none) :
    ∀ row ∈ rows, row.saplingAuthorization = none ∧ row.saplingV4Authorization = none := by
  induction aligned generalizing jobs with
  | nil => simp
  | owned owned later ih =>
    cases source with
    | cons h tail =>
      intro r mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact attachmentFreeOwned h owned
      · exact ih tail clean r rest
  | native native later ih =>
    cases source with
    | cons h tail =>
      intro r mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact clean _ (List.mem_cons_self ..)
      · exact ih tail (fun r mem => clean r (List.mem_cons_of_mem _ mem)) r rest

private theorem localOnly {providers : Providers} {scope rows}
    (mode : providers.receiptMode = .actionFull true)
    (clean : ∀ row ∈ rows, row.saplingAuthorization = none ∧ row.saplingV4Authorization = none) :
    WorkerCompletion.AuthorizationSource Blake2b256.hash providers.receiptMode scope rows := by
  rw [mode]
  exact ⟨fun _ r h => (clean r h).1, fun _ r h => (clean r h).2,
    fun impossible => Bool.noConfusion impossible, fun impossible => Bool.noConfusion impossible⟩

private theorem Transition.formats {sdk parent input scope sprout completion child}
    (edge : Transition sdk parent input scope sprout completion child) :
    ∀ tx ∈ scope.prepared.block.transactions,
      SourceTransactionFormat scope.prepared.era tx ∧ SourceBranchAuthorization scope.prepared.era tx := by
  intro tx mem
  have source := edge.preparation.transactions tx (edge.preparation.original.binding.2.1 ▸ mem)
  exact ⟨source.2.1, source.2.2.1⟩

private theorem completionFromFields {completion folded : Completion} {sprout : TreeState} {trace : List AnchorTrace}
    (sigops : folded.sigops = completion.sigops) (current : completion.sprout = sprout)
    (traceEq : completion.trace = trace) (sapling : folded.sapling = completion.sapling)
    (orchard : folded.orchard = completion.orchard) (ironwood : folded.ironwood = completion.ironwood)
    (history : folded.history = completion.history) (saplingOutputs : folded.recovered = completion.recovered)
    (orchardOutputs : folded.orchardRecovered = completion.orchardRecovered)
    (ironwoodOutputs : folded.ironwoodRecovered = completion.ironwoodRecovered)
    (combined : folded.blockCommitment = completion.blockCommitment) :
    completion = { folded with sprout := sprout, trace := trace } := by
  cases completion
  cases folded
  simp only [Completion.mk.injEq]
  exact ⟨sigops.symm, current, sapling.symm, traceEq, history.symm, saplingOutputs.symm, orchard.symm,
    orchardOutputs.symm, combined.symm, ironwood.symm, ironwoodOutputs.symm⟩

set_option maxHeartbeats 1500000 in
/-- All receipts and local authorization facts for the actual dedicated
worker are produced from the source transition. For retained replay, only
the projected external inventory must be empty; its original stored
internal receipts are never a proof input to source validity. -/
theorem Transition.localPlanFor {sdk parent} {x : Candidate} {scope sprout completion child providers replay}
    (edge : Transition sdk parent x.source scope sprout completion child)
    (selection : StartupSelection sdk providers) (equihash : Bool)
    (empty : suppliedRows providers replay x.receipts = []) :
    WorkerAttempt.LocalSource WorkerLocalExecution.interpretations providers equihash replay parent x child := by
  let source := edge.preparation
  let original := source.original
  let plan := LocalOriginalRows.selectedPlan providers scope
  have canon := original.binding.2.2.2
  have boundFold := edge.toTransitionCore.fold
  obtain ⟨treeSource, tree, realized⟩ := edge.toTransitionCore.trees
  let rowsSource := edge.originalRows selection.phgr selection.groth16
  obtain ⟨rows⟩ := LocalOriginalRows.realize selection.startup selection.script original edge.era edge.formats
    treeSource rowsSource
  have inputSource : plan.InputSource := by
    change (LocalOriginalRows.selectedPlan providers scope).InputSource
    rw [LocalOriginalRows.selectedPlan_eq selection.startup]
    exact rowsSource.state.input canon treeSource
  have verdicts : plan.mode.verdicts = true := by change providers.state.verdicts = true; rw [selection.startup.state]; rfl
  have trees : plan.mode.trees = true := by change providers.state.trees = true; rw [selection.startup.state]; rfl
  have recovery : plan.mode.recovery = true := by change providers.state.recovery = true; rw [selection.startup.state]; rfl
  have orchardRecovery : plan.mode.orchardRecovery = true := by
    change providers.state.orchardRecovery = true; rw [selection.startup.state]; rfl
  have produced := Plan.produce_source rows.produce
  have picked : rows.produced.trees = some tree := by
    have came := produced.trees
    simp only [show providers.state.trees = true from trees, ↓reduceIte] at came
    obtain ⟨actual, computed, eq⟩ := came
    exact eq.trans (congrArg some (Except.ok.inj (computed.symm.trans realized.produced)))
  have aligned := rows.aligned
  have owned := treeSlots produced picked aligned rows.shapes trees
  obtain ⟨sproutFold, traceFold, saplingFold, orchardFold, ironwoodFold, historyFold⟩ :=
    treeFoldExact (p := plan) (tree := tree) canon
      (LocalTrees.produce_sound original realized.produced) rows.folded owned
  obtain ⟨saplingRecovery, ironwoodRecovery, recovered⟩ :=
    WorkerCompletion.LocalSourceRecovery.ofProduced original recovery orchardRecovery rows.produce rows.materialize
      rows.folded (fun row mem => rows.toSchedules.cleanRecovery mem)
  obtain ⟨saplingOutputs, orchardOutputs, ironwoodOutputs⟩ := recovered.unique edge.recovered
  have alignment := source.sigopsAlignment verdicts inputSource
  have counts := plan.materialize_sigops original verdicts alignment.build rows.produce aligned rows.shapes rows.zeroSigops
  have sigops : rows.fold.sigops = completion.sigops := by
    rw [(Sigops.receipt_fold rows.folded).1, Nat.zero_add, counts.sum, edge.counts]
    rfl
  obtain ⟨⟨checkedScope, combined⟩, sameScope, checkedHeader, headerGuard⟩ :=
    WorkerCompletion.materializedHeader verdicts original canon rows.produce aligned rows.folded
  change checkedScope = scope at sameScope
  subst checkedScope
  let header : HeaderChecked := ⟨scope, combined⟩
  have combinedEq : rows.fold.blockCommitment = completion.blockCommitment := by
    rw [edge.combined]
    by_cases modern : scope.selected.headerRoot = .historyAndAuthorization
    · simp only [HeaderSource, modern] at checkedHeader
      obtain ⟨_, digest, _, exact, _, claim⟩ := checkedHeader
      simpa [modern, claim, exact] using headerGuard
    · rw [ite_eq_right modern]
      exact foldNoCommitment (p := plan) canon (original.effectivePolicy.symm ▸ modern) rows.folded
  let chosen : Option (MixedBlockValidation.SproutReady scope) := some tree.sproutReady
  have treeAgree := treeSproutAgreement tree rows.fold sproutFold traceFold
  have sameCompletion : completion = { rows.fold with sprout := tree.sprout.current, trace := tree.sprout.trace } := by
    have names : completion.sprout = tree.sprout.current ∧ completion.trace = tree.sprout.trace := by
      rw [realized.sprout_eq]
      exact ⟨edge.sproutTree, edge.sproutTrace⟩
    exact completionFromFields sigops names.1 names.2 (saplingFold.trans realized.sapling_eq)
      (orchardFold.trans realized.orchard_eq) (ironwoodFold.trans realized.ironwood_eq)
      (historyFold.trans realized.history_eq) saplingOutputs orchardOutputs ironwoodOutputs combinedEq
  have fieldEq : completion = { rows.fold with sprout := completion.sprout, trace := completion.trace } := by
    have a := congrArg Completion.sprout sameCompletion
    have b := congrArg Completion.trace sameCompletion
    exact sameCompletion.trans (by rw [a,b])
  have headerAgrees : header.combined.all (fun value => completion.blockCommitment == some value) = true :=
    combinedEq ▸ headerGuard
  let result : Accepted := ⟨header, rows.finishedRows, completion, child⟩
  have completed : WorkerCompletion.Source WorkerLocalExecution.interpretations providers.receiptMode scope
      rows.finishedRows chosen result := by
    refine ⟨rfl, rfl, ⟨parent, cursor x.source, x.source.receivedAt, original, checkedHeader,
      ⟨rows.fold, rows.folded, fieldEq⟩, headerAgrees, edge.installed⟩, boundFold,
      .owned alignment.build counts, ?_, ?_, ?_, ?_, .produced rows.scripts, rows.joinSplit rfl original.commitments.projection, ?_⟩
    · exact ironwoodOutputs ▸ ironwoodRecovery
    · exact saplingOutputs ▸ saplingRecovery
    · intro other otherFold
      have same := Except.ok.inj (otherFold.finishFacts.1.symm.trans rows.folded.finishFacts.1)
      subst other
      refine ⟨realized.noteSource edge.note (fun _ => orchardFold) (fun _ => ironwoodFold),
        realized.saplingSource edge.sapling saplingFold, ?_⟩
      change WorkerCompletion.SproutAgreement chosen rows.fold completion
      rw [sameCompletion]
      exact treeAgree
    · exact localOnly selection.startup.receiptMode
        (attachmentFree produced.slots aligned (fun r mem => rows.toSchedules.cleanAuthorization mem))
    · exact edge.history.worker (scope := scope) header rows.finishedRows edge.installed (fun value hit => by
        simpa [hit] using headerAgrees)
  have localAuth := (edge.authorization selection.saplingKey).realize original source.fold source.transactions
    selection.sapling selection.startup.action selection.startup.checkAction
  have eraCheck : providers.checkEra scope = .ok () := by
    simp [Providers.checkEra, selection.startup.selected, ExecutionConfig.supportsEra, ExecutionConfig.deployment, edge.era,
      pure, Except.pure]
  have proofRows := rows.proofSchedule
  rw [← empty] at proofRows
  exact ⟨⟨scope, source.prepare, source.rawSize, eraCheck, chosen,
    by simp [chosen, selection.startup.sprout, realized.prepared],
    by simp [show providers.state.verdicts = true from verdicts],
    rows.proofRows, rows.signedRows, rows.signedRows, rows.finishedRows, proofRows,
    rows.positive, rows.signatureSchedule, rows.captureSchedule, rows.stateSchedule,
    fun _ => rows.scriptCheck, result, completed, localAuth, rfl⟩⟩

theorem Allowed.localPlanFor {sdk parent} {x : Candidate} {child providers replay}
    (source : Allowed sdk parent x.source child)
    (selected : StartupSelection sdk providers) (equihash : Bool)
    (empty : suppliedRows providers replay x.receipts = []) :
    WorkerAttempt.LocalSource WorkerLocalExecution.interpretations providers equihash replay parent x child := by
  obtain ⟨_, _, _, edge⟩ := source
  exact edge.localPlanFor selected equihash empty

/-- Provider-free source completeness for both replay selectors on original
bytes and time alone. -/
theorem Allowed.localPlan {sdk parent input child providers} (source : Allowed sdk parent input child)
    (selected : StartupSelection sdk providers) (equihash replay : Bool) :
    WorkerAttempt.LocalSource WorkerLocalExecution.interpretations providers equihash replay parent (candidate input) child :=
  source.localPlanFor selected equihash (by
    cases replay <;> simp [suppliedRows, candidate, replayReceipts, JoinSplitSignatures.replayReceipts,
      selected.startup.signatures, ExecutionConfig.signatureMode, JoinSplitPlan.ProofRoute.wireReceipts])

/-- Previously retained internal rows are irrelevant to new authorization if
their jobs project to the empty external schedule on the actual source scope. -/
theorem Allowed.localPlanRetained {sdk parent} {x : Candidate} {child providers}
    (source : Allowed sdk parent x.source child) (selected : StartupSelection sdk providers)
    (equihash : Bool) {scope}
    (shape : Preparation parent x.source scope)
    (stored : x.receipts.map Receipt.job = providers.receiptMode.jobs scope) :
    WorkerAttempt.LocalSource WorkerLocalExecution.interpretations providers equihash true parent x child := by
  apply source.localPlanFor selected equihash
  have jobs := replayReceipts_jobs providers x.receipts
  rw [stored, WorkerInventory.configured_wire selected.startup shape.ordinary] at jobs
  exact List.map_eq_nil_iff.mp jobs

/-- Within the exact public/private agreement domain, operational format
admission implies the literal protocol-note format on the same transactions. -/
theorem Allowed.protocolTransactions {network sdk parent input child}
    (source : Allowed sdk parent input child) (agreement : ProtocolAgreement network parent input) :
    ∃ scope, Preparation parent input scope ∧
      ∀ tx ∈ scope.commitments.projection.block.transactions,
        ExperimentalReservation.SourceProtocolTransactionFormat network scope.prepared.era tx := by
  obtain ⟨scope, _, _, edge⟩ := source
  refine ⟨scope, edge.preparation, fun tx mem => ?_⟩
  exact ((ExperimentalReservation.agreement_iff_source ..).mp
    (agreement scope edge.preparation tx mem)).mp (edge.preparation.transactions tx mem).2.1

private theorem StateRows.eq_of_same {providers scope signed a b}
    (A : StateRows providers scope signed a) (B : StateRows providers scope signed b) : a = b := by
  cases A with
  | external off rows =>
    cases B with
    | external => rfl
    | assembled on _ _ => rw [off] at on; cases on
  | assembled on made woven =>
    cases B with
    | external off _ => rw [off] at on; cases on
    | assembled on' made' woven' =>
      cases Except.ok.inj (made.symm.trans made')
      exact congrArg Materialized.receipts (Except.ok.inj (woven.symm.trans woven'))

/-- The state index is functional at a fixed parent and original candidate.
This is equality of the two realized successors, not proof irrelevance of
a receipt certificate or an assumption of successful worker execution. -/
theorem Allowed.deterministic {sdk parent input a b providers}
    (left : Allowed sdk parent input a) (right : Allowed sdk parent input b)
    (selected : StartupSelection sdk providers) : a = b := by
  obtain ⟨⟨scope, prep, _, _, sprout, sprouted, _, proof, signed, captured, rows,
    proofSource, _, sigSource, captureSource, stateSource, _, result, completed, _, after⟩⟩ :=
    left.localPlan selected false false
  obtain ⟨⟨scope', prep', _, _, sprout', sprouted', _, proof', signed', captured', rows',
    proofSource', _, sigSource', captureSource', stateSource', _, result', completed', _, after'⟩⟩ :=
    right.localPlan selected false false
  cases Except.ok.inj (prep.symm.trans prep')
  cases Except.ok.inj (sprouted.symm.trans sprouted')
  cases Except.ok.inj ((proofRows_from_source proofSource).symm.trans (proofRows_from_source proofSource'))
  cases Except.ok.inj (sigSource.complete.symm.trans sigSource'.complete)
  have verdicts : providers.state.verdicts = true := by rw [selected.startup.state]; rfl
  cases (captureSource.owned_eq verdicts).trans (captureSource'.owned_eq verdicts).symm
  cases StateRows.eq_of_same stateSource stateSource'
  have one := completed.finishForM_ideal (job := 0) (noteJob := 0) (by decide) (by decide)
  have two := completed'.finishForM_ideal (job := 0) (noteJob := 0) (by decide) (by decide)
  rw [← after, ← after']
  exact congrArg Accepted.after (Except.ok.inj (one.symm.trans two))

end Zcash.Runtime.Historical.BranchProbe.LocalSource
