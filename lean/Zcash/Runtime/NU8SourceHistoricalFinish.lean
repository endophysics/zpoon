import Zcash.Runtime.NU8SourceHistorical
import Zcash.Runtime.NU8SourceHistoricalFinishFields
import Zcash.Runtime.NU8SourceHistoricalFinishAuthorization
import Zcash.Runtime.Historical.LocalSourceTreeFold
import Zcash.Primitives.Blake2b256.Proofs

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical LocalState
open Zcash.Runtime.Historical BranchProbe.LocalSource BranchProbe.LocalOriginalRows
open Zcash.Chain.Historical Zcash.Upgrades.Historical
open MixedBlockValidation (Accepted PreparedSource HeaderChecked HeaderSource)
open JoinSplitPlan (Ed25519Deployment)
open BranchProbe.WorkerCompletion

/-- Independent original data for a historical occurrence of a mixed
session. This is indexed by the previous source state and the exact next
state, not by an accepted result, receipt packet or returned worker state. -/
structure OriginalEdge (sdk : Ed25519Deployment) (sapling : SaplingGroth16.Keys)
    (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey) (parent : State)
    (input : Branch.Input) (scope : MixedBlockValidation.Prepared) (sprout : SproutConstruction.Result)
    (completion : Completion) (child : State) : Prop where
  core : TransitionCore sdk parent input scope sprout completion child
  sapling : BranchProbe.LocalOriginalGates.SaplingSource sapling scope
  action : BranchProbe.LocalOriginalGates.ActionSource scope
  joinsplit : JoinSplitSource sdk phgr groth scope
  state : StateSource scope
  recovered : LocalSourceRecovery.OriginalOutputs scope
    completion.recovered completion.orchardRecovered completion.ironwoodRecovered

private theorem commitmentScheduled {p : Plan} {sha hash before cursor receivedAt}
    (original : PreparedSource sha hash before cursor receivedAt p.scope)
    (policy : p.scope.selected.headerRoot = .historyAndAuthorization) : LocalCommitment.expected p.scope ∈ p.jobs := by
  have rule := congrArg Policy.headerRoot original.effectivePolicy
  rw [policy] at rule
  change (Zcash.Upgrades.Historical.policy p.scope.prepared.before.profile.consensus
    (p.scope.prepared.before.height + 1) p.scope.prepared.era).headerRoot = _ at rule
  let select : JobKind → Bool := fun k => decide (k = .historyAuthCommitment)
  have listed : LocalCommitment.expected p.scope ∈ p.scope.prepared.jobs := by
    rw [original.binding.2.2.2]
    simp [CanonicalNativePlan, semanticBaseJob, LocalCommitment.expected, baseJob, rule]
  have filtered : LocalCommitment.expected p.scope ∈ p.scope.prepared.jobs.filter (select ∘ Job.kind) :=
    List.mem_filter.mpr ⟨listed, rfl⟩
  rw [← p.filterState select rfl rfl rfl rfl rfl] at filtered
  exact List.mem_of_mem_filter filtered

private theorem headerOfProduced {p : Plan} {out : Produced p} {rows residual fold expected before c t}
    (original : PreparedSource Sha256.hash Blake2b256.hash before c t p.scope)
    (verdicts : p.mode.verdicts = true)
    (source : Produced.Source p out) (aligned : Aligned out.slots residual rows)
    (folded : SourceReceiptCompletion p.scope.prepared p.jobs rows 0 fold)
    (expectedValue : expected = if p.scope.selected.headerRoot = .historyAndAuthorization
      then some p.scope.prepared.block.commitment else none) :
    ∃ header : HeaderChecked, header.scope = p.scope ∧ HeaderSource Blake2b256.Model.hash header ∧
      fold.blockCommitment = expected ∧ ∀ h, header.combined = some h → expected = some h := by
  cases rule : p.scope.selected.headerRoot
  case historyAndAuthorization =>
    obtain ⟨i, atJob⟩ := List.getElem?_of_mem (commitmentScheduled original rule)
    have owner : p.mode.owner (LocalCommitment.expected p.scope).kind = .commitment := by
      simp [LocalCommitment.expected, baseJob, Mode.owner, verdicts]
    obtain ⟨w, chosen, _, _, foldedValue⟩ := p.fold_commitment source aligned folded atJob owner
    obtain ⟨_, _, _, originalClaim⟩ := chosen.commitment
    have same : expected = some w.combined := by simp [expectedValue, rule, originalClaim]
    have eqBlake : Blake2b256.hash = Blake2b256.Model.hash := funext fun p => funext (Blake2b256.hash_eq_model p)
    have interpreted := chosen.header
    rw [eqBlake] at interpreted
    refine ⟨⟨p.scope, some w.combined⟩, rfl, interpreted, foldedValue.trans same.symm, ?_⟩
    intro _ hit
    exact same.trans hit
  all_goals
    have old : p.scope.prepared.effective.headerRoot ≠ .historyAndAuthorization := by
      rw [original.effectivePolicy, rule]
      decide
    refine ⟨⟨p.scope, none⟩, rfl, by simp [HeaderSource, rule], ?_, ?_⟩
    · rw [expectedValue, rule]
      exact foldNoCommitment (p := p) original.binding.2.2.2 old folded
    · intro _ hit; cases hit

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

private theorem noteBudget {parent input scope} (source : Preparation parent input scope) :
    scope.prepared.orchardCommitments + scope.prepared.ironwoodCommitments ≤ NoteTreeStaged.maxCommitments := by
  have fold : SourcePreparedFold scope.prepared.before scope.prepared.block scope.prepared :=
    source.original.binding.1.symm ▸ source.original.binding.2.1.symm ▸ source.fold
  obtain ⟨extent, _⟩ := BranchProbe.WorkerCompletion.treeExtents source.original.commitments.projection
    source.original.binding.2.1 fold
  have bytes := extent.trans source.original.admission.shape.1
  change 820 * (scope.prepared.orchardCommitments + scope.prepared.ironwoodCommitments) ≤ 2000000 at bytes
  change _ ≤ 2000000 / 820
  omega

private theorem saplingBudget {parent input scope} (source : Preparation parent input scope) :
    scope.prepared.saplingCommitments ≤ SaplingTreeStaged.maxCommitments := by
  have fold : SourcePreparedFold scope.prepared.before scope.prepared.block scope.prepared :=
    source.original.binding.1.symm ▸ source.original.binding.2.1.symm ▸ source.fold
  obtain ⟨_, extent⟩ := BranchProbe.WorkerCompletion.treeExtents source.original.commitments.projection
    source.original.binding.2.1 fold
  have bytes := extent.trans source.original.admission.shape.1
  change 756 * scope.prepared.saplingCommitments ≤ 2000000 at bytes
  change _ ≤ 2000000 / 756
  omega

set_option maxHeartbeats 1500000 in
/-- Introduce the historical prefix witness entirely from the original
command and independent state/authorization equations. The result is built
from the unique generated canonical packet, not provided or assumed to
have passed either the historical or the mixed worker. -/
theorem OriginalEdge.allowed {m : Meaning} {providers sdk sapling phgr groth}
    {c : Branch.Controller} {input scope sprout completion child}
    (edge : OriginalEdge sdk sapling phgr groth c.active.state input scope sprout completion child)
    (profile : LocalProfile m providers sdk sapling phgr groth)
    (recovery : m.recovery = Zcash.Pools.Orchard.Recovery.LocalExec.primitives) :
    ∃ result, result.completion = completion ∧ result.after = child ∧
      Allowed m sdk sapling phgr groth c ⟨input, []⟩ scope result := by
  let plan := coveredPlan scope
  let prep := edge.core.preparation
  have canon := prep.original.binding.2.2.2
  obtain ⟨treeSource, tree, realized⟩ := edge.core.trees
  let sites : plan.InputSource := edge.state.input canon treeSource
  obtain ⟨inventory, planned⟩ := JoinSplitPlan.plan_complete scope.prepared prep.original.commitments.projection
  have callsAre : plan.residualJobs = (inventory.calls.map callReceipt).map Receipt.job := by
    rw [covered_residual (scope := scope) canon prep.ordinary]
    exact (edge.joinsplit.jobs prep.original planned).symm
  have residual : ExactNativeReceiptShapes scope.prepared plan.residualJobs (inventory.calls.map callReceipt) := by
    rw [callsAre]
    exact callReceipt_shapes _ _ (fun _ mem => callKind_of_plan planned mem)
  obtain ⟨out, packet, fold, made, woven, aligned, executed, folded⟩ :=
    plan.complete_from_source prep.original sites residual
  have produced := Plan.produce_source made
  have treeAt : out.trees = some tree := by
    have found := produced.trees
    change ∃ earlier, LocalTrees.produce scope = .ok earlier ∧ out.trees = some earlier at found
    obtain ⟨earlier, computed, same⟩ := found
    exact same.trans (congrArg some (Except.ok.inj (computed.symm.trans realized.produced)))
  have owned := treeSlots produced treeAt aligned folded.exactShapes rfl
  obtain ⟨sproutFold, traceFold, saplingFold, orchardFold, ironwoodFold, historyFold⟩ :=
    treeFoldExact (p := plan) (tree := tree) canon
      (LocalTrees.produce_sound prep.original realized.produced) folded owned
  have clean : ∀ row ∈ inventory.calls.map callReceipt, row.saplingRecovery = [] ∧ row.ironwoodRecovery = [] := by
    intro row mem
    obtain ⟨call, _, rfl⟩ := List.mem_map.mp mem
    cases call <;> exact ⟨rfl,rfl⟩
  have zero : ∀ row ∈ inventory.calls.map callReceipt, row.sigops = 0 := by
    intro row mem
    obtain ⟨call, _, rfl⟩ := List.mem_map.mp mem
    cases call <;> rfl
  have fields := FinishFields.ofProduced (m := m) (plan := plan) edge.core sites rfl rfl rfl recovery edge.recovered
    made woven folded clean zero
  obtain ⟨header, headerScope, semanticHeader, combinedEq, combined⟩ :=
    headerOfProduced (p := plan) prep.original rfl produced aligned folded edge.core.combined
  have reconstructed : completion = { fold with sprout := tree.sprout.current, trace := tree.sprout.trace } :=
    completionFromFields fields.sigops_eq
      (edge.core.sproutTree.trans (congrArg SproutConstruction.Result.current realized.sprout_eq).symm)
      (edge.core.sproutTrace.trans (congrArg SproutConstruction.Result.trace realized.sprout_eq).symm)
      (saplingFold.trans realized.sapling_eq) (orchardFold.trans realized.orchard_eq)
      (ironwoodFold.trans realized.ironwood_eq) (historyFold.trans realized.history_eq)
      fields.sapling_eq fields.orchard_eq fields.ironwood_eq combinedEq
  have sproutSource : HistoricalFinish.SproutSource scope (some tree.sproutReady) fold completion := by
    rw [reconstructed]
    exact .selected (tree.sproutWriterEq.trans (congrArg some sproutFold.symm)) traceFold
  have note := realized.noteSource edge.core.note (fun _ => orchardFold) (fun _ => ironwoodFold)
  have saplingEvidence := realized.saplingSource edge.core.sapling saplingFold
  let result : Accepted := ⟨header, packet.receipts, completion, child⟩
  have finish : FinishFacts m scope packet.receipts result fold := by
    refine ⟨headerScope, rfl, semanticHeader, fields.sigops, fields.ironwoodRecovery, fields.saplingRecovery,
      ?_, ?_, finishAuthorizationOfAligned produced.slots aligned (residualAuthorizationAbsent inventory),
      FinishFields.history edge.core header packet.receipts combined⟩
    · exact ⟨by simpa only [profile.sinsemilla] using note.initial, noteBudget prep,
        by simpa only [profile.sinsemilla] using note.orchard,
        by simpa only [profile.sinsemilla] using note.ironwood⟩
    · exact ⟨by simpa only [profile.pedersen] using saplingEvidence.initial, saplingBudget prep,
        by simpa only [profile.pedersen] using saplingEvidence.input⟩
  refine ⟨result, rfl, rfl, ⟨⟨sprout, edge.core⟩, rfl, edge.sapling, edge.action, edge.joinsplit, edge.state, ?_⟩⟩
  intro inventory' planned' produced' packet' tree' folded' made' woven' picked' foldSource'
  cases Except.ok.inj (planned.symm.trans planned')
  cases Except.ok.inj (made.symm.trans made')
  cases Except.ok.inj (woven.symm.trans woven')
  cases Option.some.inj (treeAt.symm.trans picked')
  cases Except.ok.inj (executed.symm.trans foldSource'.finishFacts.1)
  exact ⟨finish, sproutSource⟩

end Zcash.Runtime.NU8Capacity.SourceHistorical
