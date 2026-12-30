module

public import Zcash.Experimental.NU8.Acceptance.SaplingInputsConcrete
public import Zcash.Chain.Historical.SaplingSelectedCircuit

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingInputs

open Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical
open SaplingCircuit SaplingEquationCircuit
open Authorization.Shielded
open SaplingAuthorization (Ordered)

/-- The selected key checks the original authorized proof at every physical index. -/
structure V7Proofs (keys : SaplingGroth16.Keys) (b : SaplingPlan) (rep : SaplingRepresentation) : Prop where
  spendProof : ∀ (i : Nat) x, b.spends[i]? = some x →
    keys.Computed .spend (rep.spend x) (x.proof.extract b.source.owner.authCursor.bytes)
  outputProof : ∀ (i : Nat) x, b.outputs[i]? = some x →
    keys.Computed .output (rep.output x) (x.proof.extract b.source.owner.authCursor.bytes)

theorem V7BundleAt.saplingSource {p plan es i tx row v s bs k b rep e prim}
    (h : V7BundleAt p plan es i tx row v s bs k b rep e prim) : SaplingSource group b rep := by
  obtain ⟨effects, proofs, _, outputs, outputProofs, binding⟩ := h.layout
  have localAt : ∀ (j : Nat) (x : Spend), b.spends[j]? = some x →
      x.auth.site.owner = b.source.owner ∧ x.auth.site.role = .spend j x.effect.span x.proof ∧
      b.source.body.auth.spendSigs[j]? = some x.auth.site.record := by
    intro j x atX
    have hit : b.source.body.effects.spends[j]? = some x.effect := by
      rw [← effects, List.getElem?_map, atX]; rfl
    obtain ⟨y, selected⟩ := h.spendAt hit
    cases Option.some.inj (selected.plan.symm.trans atX)
    exact ⟨selected.owner, selected.role, selected.signature⟩
  refine ⟨effects, outputs, proofs, outputProofs, ?_, by rw [binding]; rfl, ?_, by rw [binding]; rfl,
    fun j x atX => (localAt j x atX).2.1, by rw [binding]; rfl, ?_, h.spends, h.outputs⟩
  · have length := congrArg List.length effects
    simp only [List.length_map] at length
    have signatures := h.wire.cardinality.2.1
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map]
    cases found : b.spends[j]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp found
      rw [List.getElem?_eq_none (by omega)]; rfl
    | some x => exact (localAt j x found).2.2.symm
  · intro x mem
    obtain ⟨j, atX⟩ := List.getElem?_of_mem mem
    exact (localAt j x atX).1
  · intro empty
    obtain ⟨_,_,_,_,anchor,_⟩ := h.wire.2.2
    rw [Zcash.Transaction.V7.Shielded.Sapling.AnchorSpec, ← effects, empty] at anchor
    exact anchor.1

/-- The full owning prepared request and plan distinguish equal proof bytes
on different branches, at different ordinals, or under different contexts. -/
structure V7CircuitTranscript where
  prepared : Policy.Prepared
  plan : MixedShielded.Plan
  ordinal : Nat
  slot : Nat
  bundle : SaplingPlan
  representation : SaplingRepresentation

/-- Reuse the shared circuit row inventory. Its `message` field is not used
by the proof system; the transcript retains all the actual per-site messages. -/
def v7CircuitPlan (b : SaplingPlan) (rep : SaplingRepresentation) : SaplingAuthorization.Plan :=
  ⟨⟨b.spends.map rep.spend, b.outputs.map rep.output, saplingBindingKey group b rep⟩, b.binding.message⟩

def V7BundleAt.circuitTranscript {p plan es i tx row v s bs k b rep e prim}
    (_ : V7BundleAt p plan es i tx row v s bs k b rep e prim) : V7CircuitTranscript :=
  ⟨p, plan, i, k, b, rep⟩

def v7CircuitProofBytes (b : SaplingPlan) : ProofBytes :=
  ⟨fun i => (b.source.body.auth.spendProofs[i]?).map (·.extract b.source.owner.authCursor.bytes),
   fun i => (b.source.body.auth.outputProofs[i]?).map (·.extract b.source.owner.authCursor.bytes)⟩

theorem V7Proofs.checkedRows {keys b rep artifact}
    (proofs : V7Proofs keys b rep) (source : SaplingSource group b rep) :
    CheckedRows (selection keys artifact) (v7CircuitPlan b rep) (v7CircuitProofBytes b) := by
  constructor
  · intro j input hit
    change (b.spends.map rep.spend)[j]? = some input at hit
    rw [List.getElem?_map] at hit
    obtain ⟨x, atX, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨_, by simp [v7CircuitProofBytes, ← source.spendProofs, List.getElem?_map, atX],
      checked_iff_local_success.mpr (proofs.spendProof j x atX)⟩
  · intro j input hit
    change (b.outputs.map rep.output)[j]? = some input at hit
    rw [List.getElem?_map] at hit
    obtain ⟨x, atX, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨_, by simp [v7CircuitProofBytes, ← source.outputProofs, List.getElem?_map, atX],
      checked_iff_local_success.mpr (proofs.outputProof j x atX)⟩

theorem V7Proofs.circuitOrdered {keys artifact} {t : V7CircuitTranscript}
    (proofs : V7Proofs keys t.bundle t.representation) (source : SaplingSource group t.bundle t.representation)
    (matrices : checkSystems artifact = true) (setup : (selection keys artifact).Setup)
    {returns : V7CircuitTranscript → Option Assignments}
    (extract : SaplingCircuit.ProofExtraction (selection keys artifact) returns t
      (v7CircuitPlan t.bundle t.representation) (v7CircuitProofBytes t.bundle)) :
    ∃ a, returns t = some a ∧ SatisfiedRows artifact (v7CircuitPlan t.bundle t.representation) a ∧
      Ordered group Concrete.primitives (v7CircuitPlan t.bundle t.representation) (projectAssignment a) := by
  obtain ⟨a, returned, sat⟩ := extract setup (proofs.checkedRows source)
  refine ⟨a, returned, sat, sat.ordered (selected matrices) ?_ ?_⟩
  · intro input mem
    change input ∈ t.bundle.spends.map t.representation.spend at mem
    obtain ⟨x, inBundle, rfl⟩ := List.mem_map.mp mem
    have rel := source.spendRepresentation x inBundle
    exact ⟨rel.cv.valid, rel.rk.valid⟩
  · intro input mem
    change input ∈ t.bundle.outputs.map t.representation.output at mem
    obtain ⟨x, inBundle, rfl⟩ := List.mem_map.mp mem
    have rel := source.outputRepresentation x inBundle
    exact ⟨rel.cv.valid, rel.ephemeral.valid⟩

/-- Only the binding opening and the associated commitment assumption are
needed after proof extraction. Both refer to this actual raw assignment return. -/
structure V7BalanceSecurity (t : V7CircuitTranscript) (r : BalanceReturns V7CircuitTranscript) : Prop where
  binding : Zcash.Primitives.RedJubjub.ProtocolValid .binding
      (v7CircuitPlan t.bundle t.representation).bindingKey t.bundle.binding.message.val t.bundle.binding.signature →
    ∃ k, r.binding t = some k ∧ group.scale 8 (v7CircuitPlan t.bundle t.representation).bindingKey =
      group.scale 8 (group.scale (Int.ofNat k.val) group.randomnessBase)
  pair : ∀ a k, r.assignments t = some a → r.binding t = some k → r.paired t (projectAssignment a) k
  noEquivocation : ∀ a k, r.assignments t = some a → r.binding t = some k → r.paired t (projectAssignment a) k →
    ¬ DistinctValueOpenings group (v7CircuitPlan t.bundle t.representation).bindingKey
      (residual (projectAssignment a).spends (projectAssignment a).outputs t.bundle.source.owner.balance)
      (totalRandomness (projectAssignment a).spends (projectAssignment a).outputs) k

theorem V7BalanceSecurity.net {t r a} (security : V7BalanceSecurity t r)
    (assigned : r.assignments t = some a)
    (ordered : Ordered group Concrete.primitives (v7CircuitPlan t.bundle t.representation) (projectAssignment a))
    (signature : Zcash.Primitives.RedJubjub.ProtocolValid .binding
      (v7CircuitPlan t.bundle t.representation).bindingKey t.bundle.binding.message.val t.bundle.binding.signature)
    (bounds : t.bundle.spends.length < 65536 ∧ t.bundle.outputs.length < 65536)
    (signed : SignedBalance t.bundle.source.owner.balance) :
    t.bundle.source.owner.balance = (projectAssignment a).net := by
  let w := projectAssignment a
  let balance := t.bundle.source.owner.balance
  have key : (v7CircuitPlan t.bundle t.representation).bindingKey =
      group.commitInt (residual w.spends w.outputs balance) (totalRandomness w.spends w.outputs) := by
    have spendCV := ordered.openings.1
    have outputCV := ordered.openings.2
    simp only [v7CircuitPlan, List.map_map, Function.comp_def] at spendCV outputCV
    change saplingBindingKey group t.bundle t.representation = _
    rw [saplingBindingKey, spendCV, outputCV, bindingKey_residual Jubjub.laws]
  obtain ⟨k, atK, cleared⟩ := security.binding signature
  have modular : residual w.spends w.outputs balance % (jubjubR : Int) = 0 := by
    by_contra nonzero
    exact security.noEquivocation a k assigned atK (security.pair a k assigned atK)
      (distinctOpenings_of_nonzero Jubjub.laws _ _ _ _ key k cleared nonzero)
  have ns : w.spends.length < 2 ^ 64 := by
    rw [← ordered.spends.lengths]
    exact Nat.lt_trans (by simpa [v7CircuitPlan] using bounds.1 : _ < 65536) (by decide)
  have no : w.outputs.length < 2 ^ 64 := by
    rw [← ordered.outputs.lengths]
    exact Nat.lt_trans (by simpa [v7CircuitPlan] using bounds.2 : _ < 65536) (by decide)
  have zero := residual_eq_zero_of_mod _ _ _ ns no signed modular
  exact (Int.sub_eq_zero.mp zero).symm

end Zcash.Experimental.NU8.Acceptance.SaplingInputs
