import Zcash.Runtime.Historical.LocalOriginalGatesActionSites
import Zcash.Runtime.Historical.LocalOriginalGatesActionProof
import Zcash.Validation.Historical.Ironwood.Selected
import Zcash.Primitives.RedPallas.Proofs

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Primitives.Ironwood
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization Zcash.Upgrades.Historical
open Zcash.Pools.Orchard.Statement

/-- Independent field representations. Signature inventory length is a wire
consequence and is not supplied here. -/
structure ActionValid (site : Occurrence) : Prop where
  anchor : site.tail.anchor.value < pallasQ
  actions : ∀ action ∈ site.component.actions, ActionDomain action
  digest : site.transaction.DigestDomain site.job.previousOutputs
  equations : ∀ plan, SourcePlan Primitives.Pallas.group Blake2b256.hash site plan →
    ProofEquation (Ironwood.input site plan) ∧
    (∀ a ∈ plan.actions, Primitives.RedPallas.Valid .spendAuth a.inputs.rk.representation.toWireBytes
      plan.message.val (a.signature.extract site.transaction.bytes)) ∧
    Primitives.RedPallas.Valid .binding plan.bindingKey.representation.toWireBytes
      plan.message.val site.bindingSignature

/-- Equations and canonical representations at the original Action sites.
The original-layout antecedent is discharged by `ActionSource.realize`. -/
def ActionSource (scope : MixedBlockValidation.Prepared) : Prop :=
  ∀ (site : Occurrence) raw, site.Original scope.prepared scope.commitments.projection raw → ActionValid site

private theorem proofDomain {site : Occurrence} {prepared projection raw plan}
    (original : site.Original prepared projection raw)
    (source : SourcePlan Primitives.Pallas.group Blake2b256.hash site plan) :
    Selected.Supported (Ironwood.input site plan) := by
  have count : (Ironwood.input site plan).actions.length = site.component.actions.length :=
    (List.length_map _).trans source.actionCount
  refine ⟨⟨by rw [count]; exact original.selected.size, ?_⟩, ?_⟩
  · intro i member
    change i ∈ plan.actions.map ActionUse.inputs at member
    obtain ⟨use, atPlan, rfl⟩ := List.mem_map.mp member
    obtain ⟨index, atUse⟩ := List.getElem?_of_mem atPlan
    obtain ⟨_, _, _, _, row, _⟩ := source.actionAt atUse
    have restriction := row.crossAddress
    change use.inputs.CircuitDomain site.revision
    cases rev : site.revision <;> cases pool : site.pool <;>
      simp_all [PublicInputs.CircuitDomain, Pool.crossAddress]
  · rw [count, (Ironwood.proofReadback (plan := plan) original).2.2]
    change Selected.SpanLength site.revision site.component.actions.length site.tail.proof.length
    cases rev : site.revision with
    | insecurePreNu62 => trivial
    | fixedPostNu62 => exact original.selected.proofSize (by simp [rev])
    | postNu63 => exact original.selected.proofSize (by simp [rev])

/-- The full-local gate consumes the selected Action owners and derives both
aggregate and signature decisions without native verification receipts. -/
theorem ActionSource.realize {sha blake parent raw time scope} (source : ActionSource scope)
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw, 0, raw.size⟩ time scope)
    (fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared)
    (transactions : TransactionAdmission parent scope) :
    Ironwood.LocalAuthorization.Source Ironwood.LocalDecision.check true scope := by
  intro job selected
  obtain ⟨member, covered⟩ := List.mem_filter.mp selected
  change MixedBlockValidation.coveredActionJob scope.prepared.era job = true at covered
  have kind : ∃ pool : Pool, job.kind = pool.jobKind := by
    cases k : job.kind <;> simp [MixedBlockValidation.coveredActionJob, k] at covered
    · exact ⟨.orchard, rfl⟩
    · exact ⟨.ironwood, rfl⟩
  obtain ⟨pool, kind⟩ := kind
  obtain ⟨site, eq, original⟩ := actionOriginal prep fold transactions member kind
  have valid := source site raw original
  refine ⟨⟨site, raw, eq, original,
    ⟨valid.anchor, original.signed_and_signatures.2.symm, valid.actions, valid.digest⟩, ?_⟩⟩
  intro plan normalized
  have support := proofDomain original normalized
  obtain ⟨proof, spends, binding⟩ := valid.equations plan normalized
  exact ⟨proof.check support.domain support.length, fun _ =>
    ⟨fun a mem => (Primitives.RedPallas.verify_iff _ _ _ _).mpr (spends a mem),
      (Primitives.RedPallas.verify_iff _ _ _ _).mpr binding⟩⟩

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates
