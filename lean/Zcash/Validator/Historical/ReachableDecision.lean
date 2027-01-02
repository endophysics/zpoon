import Zcash.Validator.Historical.OriginalDecisionValidate

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical.BranchProbe Zcash.Runtime.Historical.BranchProbe.LocalSource
open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Primitives Zcash.Upgrades.Historical WorkerReplay

/-- The nonempty local decision domain before any component verdict. The two
computed roots need not agree with the header. The retained cache geometry
is deliberately absent: it is a property of the checked ancestry. -/
structure OriginalInput (sdk : Deployment) (parent : State) (input : Input)
    (era : Era) (commitments : MixedBlockCommitments.Result) : Prop where
  deployment : SupportedDeployment sdk parent era
  original : MixedBlockCommitments.Source Sha256.hash Blake2b256.hash (cursor input) commitments
  nonempty : commitments.projection.block.transactions ≠ []
  rawSize : input.raw.size ≤ Zcash.Types.maxBlockBytes
  parentHash : commitments.projection.block.parentHash = parent.tip
  clock : TimeEligible parent input commitments.projection.block

private theorem frontier {state : NotePoolState}
    (represented : ∃ leaves, NoteTreeValidation.TreeRepresents LocalTrees.sinsemilla leaves state.current)
    (inactive : state.active = false → state = emptyOrchardState) : FrontierSource state := by
  obtain ⟨_,tree,format,count,rep,_⟩ := represented
  exact ⟨fun h => congrArg NotePoolState.current (inactive h), tree, format, rep.length.symm.trans count.symm⟩

theorem OriginalInput.domain {memory sdk root h i s x path era commitments}
    (source : OriginalInput sdk path.state x.source era commitments) (founded : Founded root)
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path) :
    LocalDecisionDomain sdk path.state x.source era commitments := by
  have prior := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  have note := (current.parentRead founded received).note
  exact ⟨⟨source.deployment,source.original,source.nonempty,source.rawSize,
    ⟨fun _ => frontier note.orchard prior.orchardInactive,
     fun _ => frontier note.ironwood prior.ironwoodInactive⟩⟩,source.parentHash,source.clock⟩

/-- The real command has an effect even when a checked result cannot be
sealed. Only a returned token identifies a new retained successor. That
successor can immediately be used as a parent for a different submission. -/
theorem validate_reachable_decision {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (founded : Founded root) (source : OriginalInput sdk path.state x.source era commitments)
    (host : OriginalDecisionHost memory s h i x path) (finish : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧ RegistryRead j ∧
      OriginalValidationAt memory sdk s h i j x path commitments out ∧
      ∀ r, out = .ok r → RetainedSuccessor x r.state r ∧ Valid sdk path.state x.source r.state ∧
        ∀ input, ParentRead r.state input) := by
  refine (validate_original_decision current received (source.domain founded current received)
    (current.parentRead founded received) host finish).weaken ?_
  rintro out t ⟨j,live,effect⟩
  have interpreted := live.registryRead founded
  refine ⟨j,live,interpreted,effect,?_⟩
  obtain ⟨_,_,_,_,_,result⟩ := effect
  cases result with
  | checked kept =>
    intro r accepted
    cases accepted
    have read := interpreted.retained _ (findTip_member kept.retained.hit)
    exact ⟨kept.token.state.symm ▸ kept.token, kept.token.state.symm ▸ kept.source,
      kept.retained.child.symm ▸ read⟩
  | refused | withheld => intro _ eq; cases eq

end Zcash.Validator.Historical.Proofs
