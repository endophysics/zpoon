import Zcash.Runtime.Historical.LocalOriginalGatesActionCodec
import Zcash.Primitives.Ironwood.Selected
import Zcash.Validation.Historical.Ironwood.LocalDecision

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates

open Zcash.Snark Zcash.Primitives.Ironwood Zcash.Pools.Orchard.Statement
open Zcash.Arithmetic (Fp)

local instance : Inhabited VestaG := ⟨0⟩

private theorem sdkValidated {b : Input} (dom : Selected.InDomain b) :
    ∃ v, validateInstances? (shape := (Selected.parameters b.revision).shape b.actions.length)
      (Selected.parameters b.revision).vk (Selected.sdkColumns b) = some v ∧ v.columns = Selected.sdkColumns b := by
  let k := Selected.parameters b.revision
  have nc : k.circuit.numInstanceColumns = 1 := by
    change (Selected.parameters b.revision).circuit.numInstanceColumns = 1
    cases b.revision <;> rfl
  have rows : 10 ≤ instanceUsableRows (shape := k.shape b.actions.length) k.vk := by
    change 10 ≤ (Selected.parameters b.revision).vk.n - ((Selected.parameters b.revision).vk.blindingFactors + 1)
    cases b.revision <;> decide
  have cols (p : Fin b.actions.length) : (Selected.sdkColumns b p).length = 1 := by
    simpa using congrArg List.length (Selected.sdkWidths dom p)
  have count : InstancesHaveExpectedColumnCount (shape := k.shape b.actions.length) (Selected.sdkColumns b) :=
    fun p => (cols p).trans nc.symm
  have fit : InstanceColumnsFit (shape := k.shape b.actions.length) k.vk (Selected.sdkColumns b) := by
    intro p c
    have hc : c.val = 0 := by
      have bound := c.isLt
      have length := cols p
      omega
    have fetched : ((Selected.sdkColumns b p).map List.length)[c.val]? =
        some (((Selected.sdkColumns b p).get c).length) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem c.isLt]
      rfl
    rw [Selected.sdkWidths dom p, hc] at fetched
    have width : 10 = ((Selected.sdkColumns b p).get c).length := Option.some.inj fetched
    exact width ▸ rows
  let valid : ValidatedInstances (shape := k.shape b.actions.length) k.vk :=
    ⟨Selected.sdkColumns b, count, fit⟩
  refine ⟨valid, ?_, rfl⟩
  change validateInstances? k.vk (Selected.sdkColumns b) = some valid
  simp only [validateInstances?, count, fit, dite_true, valid]

/-- The verifier equation on the source-selected revision's SDK columns.
Neither the instance validator nor the proof parser appears in this relation. -/
def ProofEquation (b : Input) : Prop :=
  let k := Selected.parameters b.revision
  let commitments : Fin b.actions.length → Nat → VestaG := fun p c => k.commit ((Selected.sdkColumns b p).getD c [])
  Describes k.description k.vk k.vk ∧
  (∀ p (c : Fin k.circuit.numInstanceColumns), commitments p c ≠ 0) ∧
  ∃ (ps : ProofString (k.shape b.actions.length) Fp VestaG) (rest : List UInt8),
    RepresentedProof ps ∧ b.proof.data.toList = serializeProof ps ++ rest ∧ (Selected.reader b.revision).Allows rest ∧
    DeployedAccepts (k.shape b.actions.length) k.urs k.domain k.vk commitments ps
      (deriveChallengesForStatement halo2Transcript (keyDigest k.description) commitments ps)

/-- Derive the actual selected verifier's decision using the existing SDK
column and canonical byte correspondences. -/
theorem ProofEquation.check {b : Input} (equation : ProofEquation b) (domain : Selected.InDomain b)
    (length : Selected.SpanLength b.revision b.actions.length b.proof.size) :
    Zcash.Validation.Historical.Ironwood.LocalDecision.check b = .accepted := by
  let k := Selected.parameters b.revision
  obtain ⟨v, built, columns⟩ := sdkValidated domain
  have commitmentsEq : v.commitments k.commit = fun p c => k.commit ((Selected.sdkColumns b p).getD c []) := by
    funext p c
    unfold ValidatedInstances.commitments
    rw [columns]
  obtain ⟨describes, nonzero, ps, rest, represented, bytes, allows, verified⟩ := equation
  have accepts : k.AcceptsWith (Selected.reader b.revision)
      b.actions.length (Selected.sdkColumns b) b.proof.data.toList := by
    refine ⟨v, built, describes, ?_, ps, rest, by rw [bytes]; exact represented.read rest, allows, ?_⟩
    · rw [commitmentsEq]
      exact nonzero
    · rw [commitmentsEq]
      exact verified
  exact Zcash.Validation.Historical.Ironwood.LocalDecision.check_iff.mpr
    ⟨⟨domain, length⟩, (Selected.sdk_accepts_iff domain).mp accepts⟩

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates
