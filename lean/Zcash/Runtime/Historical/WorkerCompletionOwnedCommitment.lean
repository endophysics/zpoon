module

public import Zcash.Validation.Historical.LocalStateVerdicts

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Upgrades.Historical
open MixedBlockValidation (PreparedSource HeaderChecked HeaderSource)

/-- The selected policy has an original commitment slot. Independent proof
and signature ownership cannot remove it from the compatibility schedule. -/
private theorem commitmentScheduled {p : Plan} {sha hash before cursor receivedAt}
    (prepared : PreparedSource sha hash before cursor receivedAt p.scope)
    (canonical : CanonicalPlan p.scope.prepared)
    (policy : p.scope.selected.headerRoot = .historyAndAuthorization) :
    LocalCommitment.expected p.scope ∈ p.jobs := by
  have rule := congrArg Policy.headerRoot prepared.effectivePolicy
  rw [policy] at rule
  change (Zcash.Upgrades.Historical.policy p.scope.prepared.before.profile.consensus
    (p.scope.prepared.before.height + 1) p.scope.prepared.era).headerRoot = _ at rule
  let select : JobKind → Bool := fun k => decide (k = .historyAuthCommitment)
  have listed : LocalCommitment.expected p.scope ∈ p.scope.prepared.jobs := by
    rw [canonical]
    simp [CanonicalNativePlan, semanticBaseJob, LocalCommitment.expected, baseJob, rule]
  have filtered : LocalCommitment.expected p.scope ∈ p.scope.prepared.jobs.filter (select ∘ Job.kind) :=
    List.mem_filter.mpr ⟨listed, rfl⟩
  rw [← p.filterState select rfl rfl rfl rfl rfl] at filtered
  exact List.mem_of_mem_filter filtered

/-- The header's original claim and the compatibility fold have the same
covered ZIP-244 value, derived against the retained parent. Earlier rules
have no combined component and do not require a replacement receipt. -/
theorem materializedHeader {p : Plan} {out : Produced p} {packet : Materialized p}
    {rows sha before cursor receivedAt fold}
    (selected : p.mode.verdicts = true)
    (prepared : PreparedSource sha Blake2b256.hash before cursor receivedAt p.scope)
    (canonical : CanonicalPlan p.scope.prepared)
    (produced : p.produce = .ok out)
    (aligned : Aligned out.slots rows packet.receipts)
    (folded : SourceReceiptCompletion p.scope.prepared p.jobs packet.receipts 0 fold) :
    ∃ header : HeaderChecked, header.scope = p.scope ∧ HeaderSource Blake2b256.hash header ∧
      header.combined.all (fun value => fold.blockCommitment == some value) = true := by
  cases policy : p.scope.selected.headerRoot
  case historyAndAuthorization =>
    obtain ⟨i, atJob⟩ := List.getElem?_of_mem (commitmentScheduled prepared canonical policy)
    have owner : p.mode.owner (LocalCommitment.expected p.scope).kind = .commitment := by
      simp [LocalCommitment.expected, baseJob, Mode.owner, selected]
    obtain ⟨w, proof, _, _, installed⟩ := p.fold_commitment (Plan.produce_source produced) aligned folded atJob owner
    exact ⟨⟨p.scope, some w.combined⟩, rfl, proof.header, by simp [installed]⟩
  all_goals exact ⟨⟨p.scope, none⟩, rfl, by simp [HeaderSource, policy], rfl⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
