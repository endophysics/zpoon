module

public import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Input

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded.Ironwood

open Zcash.Primitives.Ironwood

open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Experimental.NU8.Authorization.Shielded

/-- The selected pool's value-commitment fold and its own public delta. -/
def bindingKey (g : GroupOps) (p : ActionPlan) (inputs : List PublicInputs) : Point :=
  g.bindingKey (inputs.map PublicInputs.cv) p.source.owner.balance

def bindingMessage (p : ActionPlan) : Hash32 :=
  Hash32.ofWireBytes32 p.binding.message.val p.binding.message.property

/-- Residual conditions for this successful witness list. Binding extraction
uses the binding site's own message and signature. Association and commitment
non-equivocation are independent of both proof and signature verification. -/
structure BindingConditions (g : GroupOps) (primitives : Primitives) (sem : ActionSemanticAlgorithms)
    (p : ActionPlan) (key : Point) (ws : List AuxiliaryInputs) {Transcript : Type} (t : Transcript) where
  protocolBases : primitives.ProtocolBases g
  bindingReturned : ZeroOpening g key → Prop
  paired : Transcript → Point → Hash32 → CommitmentOpening → CommitmentOpening → Prop
  bindingSignature : sem.bindingSignature p.pool key p.binding.message p.binding.signature →
    ∃ zero, bindingReturned zero
  associate : ∀ zero, bindingReturned zero → paired t key (bindingMessage p)
    (residualOpening ws p.source.owner.balance) zero.opening
  commitmentSecurity : TranscriptNoEquivocation g paired t key (bindingMessage p)

/-- Specialize the existing finite extraction interface once the successful
formal branch has delivered this exact ordered list. No implication from
native proof acceptance or from a signature verdict supplies that branch. -/
def actionExtractionOfOrdered {g primitives sem p inputs ws Transcript} {t : Transcript}
    (ordered : OrderedActions (ActionRelation g primitives .postNu63) (p.actions.map inputs) ws)
    (conditions : BindingConditions g primitives sem p (bindingKey g p (p.actions.map inputs)) ws t) :
    ActionExtraction g primitives sem p inputs Transcript t := by
  let key := g.bindingKey (p.actions.map (fun a => (inputs a).cv)) p.source.owner.balance
  have residual : BindingConditions g primitives sem p key ws t := by
    simpa only [key, bindingKey, List.map_map, Function.comp_def] using conditions
  exact {
    protocolBases := residual.protocolBases
    actionReturned := (· = ws)
    bindingReturned := residual.bindingReturned
    paired := residual.paired
    actionProof := fun _ => ⟨ws, rfl, ordered⟩
    bindingSignature := residual.bindingSignature
    associate := fun _ zero same returned => same.symm ▸ residual.associate zero returned
    commitmentSecurity := residual.commitmentSecurity }

/-- The existing conditional balance reduction, retaining the exact successful
formal witness list (including order and multiplicity) in its conclusion. -/
theorem hiddenBalanceOfOrdered {g primitives sem p inputs ws Transcript} {t : Transcript}
    (ordered : OrderedActions (ActionRelation g primitives .postNu63) inputs ws)
    (count : inputs.length < 2 ^ 16) (laws : GroupLaws g) (signed : SignedBalance p.source.owner.balance)
    (binding : sem.bindingSignature p.pool (bindingKey g p inputs) p.binding.message p.binding.signature)
    (conditions : BindingConditions g primitives sem p (bindingKey g p inputs) ws t) :
    p.source.owner.balance = totalNet ws := by
  obtain ⟨zero, returned⟩ := conditions.bindingSignature binding
  exact conditionalBalance laws (BundleOpenings.of_actionRelations ordered) p.source.owner.balance
    (by simpa only [List.length_map] using count) signed zero
    (conditions.associate zero returned) conditions.commitmentSecurity

end Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
