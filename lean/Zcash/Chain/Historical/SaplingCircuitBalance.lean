module

public import Zcash.Chain.Historical.SaplingCircuitV4
public import Zcash.Chain.Historical.SaplingLifecycle.V4Balance

@[expose] public section

namespace Zcash.Validation.Historical.SaplingCircuit

open Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Blake2b256 (Digest)
open SaplingAuthorization (Algorithms Witnesses)

/-- The extra binding-signature resources are independent of proof-system
extraction. Pairing is for the semantic projection of this actual return. -/
structure BalanceReturns (Transcript : Type) where
  assignments : Transcript → Option Assignments
  binding : Transcript → Option (Fin jubjubR)
  paired : Transcript → Witnesses → Fin jubjubR → Prop

def BalanceReturns.proofs {T artifact} (r : BalanceReturns T) (c : Correspondence artifact) (t : T) :
    Option Witnesses := (r.assignments t).map c.project

theorem BalanceReturns.projected {T artifact} {r : BalanceReturns T} {c : Correspondence artifact} {t a}
    (returned : r.assignments t = some a) : r.proofs c t = some (c.project a) := by
  simp [proofs, returned]

/-- The original role-specific signature interpretations, separately from
Spend/Output proof extraction. -/
structure SignatureMeaning (alg : Algorithms) (red : RedJubjubPrimitives) : Prop where
  authorization : ∀ (key : Point) (message : Digest) sig, key.WellFormed → alg.spendAuthorization key message sig →
    RedJubjub.SpendValid Coordinates.group red key message sig
  binding : ∀ (key : Point) (message : Digest) sig, key.WellFormed → alg.bindingAuthorization key message sig →
    RedJubjub.BindingValid Coordinates.group red key message sig

structure V4SignatureMeaning (alg : Algorithms) (red : RedJubjubPrimitives) (policy : SaplingV4.SignaturePolicy) : Prop where
  authorization : ∀ (key : Point) (message : Digest) sig, key.WellFormed → alg.spendAuthorization key message sig →
    SaplingV4.SpendValid policy Coordinates.group red key message sig
  binding : ∀ (key : Point) (message : Digest) sig, key.WellFormed → alg.bindingAuthorization key message sig →
    SaplingV4.BindingValid policy Coordinates.group red key message sig

theorem SignatureMeaning.forV4 {alg red} (m : SignatureMeaning alg red) (policy : SaplingV4.SignaturePolicy) :
    V4SignatureMeaning alg red policy :=
  ⟨fun key msg sig h auth => SaplingV4.SignatureValid.of_canonical policy (m.authorization key msg sig h auth),
   fun key msg sig h auth => SaplingV4.SignatureValid.of_canonical policy (m.binding key msg sig h auth)⟩

end Zcash.Validation.Historical.SaplingCircuit

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Pools.Sapling.Statement Zcash.Primitives.Historical SaplingCircuit

/-- Use the existing hidden-balance and lifecycle results with the proof
return fixed to the circuit's mathematical projection. -/
def BalanceModel.ofCircuit {artifact} (c : Correspondence artifact) (r : BalanceReturns Transcript)
    (native : Native) (alg : Algorithms) (red : RedJubjubPrimitives) (findGroupHash : String → String → Point) :
    BalanceModel := ⟨Concrete.primitives, red, findGroupHash, native, alg, ⟨r.proofs c, r.binding, r.paired⟩⟩

structure CircuitBalanceEvents {system} (s : Selection system) (c : Correspondence s.artifact)
    (r : BalanceReturns Transcript) (native : Native) (alg : Algorithms) (red : RedJubjubPrimitives)
    (t : Transcript) : Prop where
  adapter : AdapterMeaning native t.receipt
  sound : BatchSound native alg t.source.job t.batch
  signatures : SignatureMeaning alg red
  extract : ProofExtraction s r.assignments t t.plan t.source.circuitProofBytes
  binding : RedJubjub.BindingValid Coordinates.group red t.plan.bindingKey t.plan.message t.batch.bindingSignature →
    ∃ k, r.binding t = some k ∧ Coordinates.group.scale 8 t.plan.bindingKey =
      Coordinates.group.scale 8 (Coordinates.group.scale (Int.ofNat k.val) Coordinates.group.randomnessBase)
  associate : ∀ a k, r.assignments t = some a → r.binding t = some k → r.paired t (c.project a) k
  security : NoEquivocation Coordinates.group ⟨r.proofs c, r.binding, r.paired⟩ t

/-- A signature-only interpretation plus witnesses already projected from
satisfied constraints. This theorem does not take `VerifierMeaning`. -/
theorem AcceptedUse.circuitStatements {hash result raw source receipt plan native alg red w}
    (use : AcceptedUse hash result raw source receipt plan) (adapter : AdapterMeaning native receipt)
    (sound : BatchSound native alg source.job (plan.batch source)) (signatures : SignatureMeaning alg red)
    (ordered : Ordered Coordinates.group Concrete.primitives plan w) :
    Statements Coordinates.group Concrete.primitives red raw source plan := by
  obtain ⟨queued, validated⟩ := use.operations adapter
  constructor
  · intro index i found
    obtain ⟨_, proof, signature, _, _, _, _, _, _, _, related, hp, hs, _, _, _, _, _, _, row, explicit, _⟩ :=
      use.inputs.spendAt use.original found
    have signed := (sound.spend queued validated index _ i plan.message row explicit related.rk.valid rfl rfl).2
    obtain ⟨w, _, meaning⟩ := ordered.spends.atLeft found
    exact ⟨proof, signature, hp, hs, ⟨related.cv.external, related.rk.external⟩, ⟨w, meaning⟩,
      signatures.authorization _ _ _ related.rk.valid signed⟩
  · intro index i found
    obtain ⟨_, proof, _, _, _, _, _, related, hp, _, _, _, _, _, _⟩ := use.inputs.outputAt use.original found
    obtain ⟨w, _, meaning⟩ := ordered.outputs.atLeft found
    exact ⟨proof, hp, ⟨related.cv.external, related.ephemeral.external⟩, w, meaning⟩
  · have key := use.inputs.binding_wellFormed Jubjub.laws
    have sig := signatures.binding _ _ _ key (sound.binding queued validated plan.bindingKey plan.message key rfl rfl)
    simpa [Plan.batch, Occurrence.bindingSignature, use.original.bytes] using sig

theorem AcceptedUse.circuitHiddenBalance {hash result raw source receipt plan system} {s : Selection system}
    (use : AcceptedUse hash result raw source receipt plan) (c : Correspondence s.artifact) (setup : s.Setup)
    {r native alg red} (findGroupHash : String → String → Point)
    (events : CircuitBalanceEvents s c r native alg red (transcript source receipt plan))
    (checked : CheckedRows s plan source.circuitProofBytes) :
    ∃ a, r.assignments (transcript source receipt plan) = some a ∧ SatisfiedRows s.artifact plan a ∧
      HiddenBalance (BalanceModel.ofCircuit c r native alg red findGroupHash) raw source receipt plan (c.project a) := by
  obtain ⟨a, rawReturn, satisfied, ordered⟩ := use.circuitOrdered c setup events.extract checked
  have verified := use.verifiedProofs events.adapter events.sound
  have statements := use.circuitStatements events.adapter events.sound events.signatures ordered
  have signature : RedJubjub.BindingValid Coordinates.group red plan.bindingKey plan.message
      (plan.batch source).bindingSignature := by
    rw [(use.inputs.inventory use.original).2.2.2.2.1]
    exact statements.binding
  obtain ⟨k, pk, cleared⟩ := events.binding signature
  have pair : Returned ⟨r.proofs c, r.binding, r.paired⟩ (transcript source receipt plan) (c.project a) k :=
    ⟨BalanceReturns.projected rawReturn, pk, events.associate a k rawReturn pk⟩
  have key := use.inputs.bindingResidual Jubjub.laws ordered
  have modular := pair.modular Jubjub.laws events.security key cleared
  obtain ⟨ns, no, signed⟩ := use.original.ranges use.inputs ordered
  have zero := residual_eq_zero_of_mod _ _ _ ns no signed modular
  refine ⟨a, rawReturn, satisfied, verified, statements, ordered, ⟨k, pair, cleared⟩, key, ?_, modular,
    (Int.sub_eq_zero.mp zero).symm⟩
  rw [key]
  exact Jubjub.laws.commitSubgroup _ _

end Zcash.Validation.Historical.SaplingAuthorization

namespace Zcash.Validation.Historical.SaplingV4

open Zcash.Pools.Sapling.Statement Zcash.Primitives.Historical SaplingCircuit
open SaplingAuthorization (Algorithms Ordered)

def BalanceModel.ofCircuit {artifact} (c : Correspondence artifact) (r : BalanceReturns Transcript) (native : Native) :
    BalanceModel := ⟨⟨native, r.proofs c⟩, r.binding, r.paired⟩

structure CircuitBalanceEvents {system} (s : Selection system) (c : Correspondence s.artifact)
    (r : BalanceReturns Transcript) (native : Native) (alg : Algorithms) (red : RedJubjubPrimitives)
    (t : Transcript) : Prop where
  adapter : AdapterMeaning native t.source t.receipt
  sound : BatchSound native alg t.source.job t.batch
  signatures : V4SignatureMeaning alg red t.source.policy
  extract : ProofExtraction s r.assignments t t.plan t.source.circuitProofBytes
  binding : BindingValid t.source.policy Coordinates.group red t.plan.bindingKey t.plan.message t.batch.bindingSignature →
    ∃ k, r.binding t = some k ∧ Coordinates.group.scale 8 t.plan.bindingKey =
      Coordinates.group.scale 8 (Coordinates.group.scale (Int.ofNat k.val) Coordinates.group.randomnessBase)
  associate : ∀ a k, r.assignments t = some a → r.binding t = some k → r.paired t (c.project a) k
  security : ∀ a k, r.assignments t = some a → r.binding t = some k → r.paired t (c.project a) k →
    ¬ DistinctValueOpenings Coordinates.group t.plan.bindingKey
      (residual (c.project a).spends (c.project a).outputs t.source.balance)
      (totalRandomness (c.project a).spends (c.project a).outputs) k

theorem circuitStatements {gHash source plan native alg red w}
    (inputs : SourcePlan Coordinates.group gHash source plan)
    (queued : native.queued source.job (batch plan source)) (validated : native.validated source.job (batch plan source))
    (sound : BatchSound native alg source.job (batch plan source)) (signatures : V4SignatureMeaning alg red source.policy)
    (ordered : Ordered Coordinates.group Concrete.primitives plan w) :
    Statements Coordinates.group Concrete.primitives red source plan := by
  constructor
  · intro index i found
    obtain ⟨row, atRow, related, consumed⟩ := inputs.spendAt found
    have signed := (sound.spend queued validated index _ i plan.message consumed rfl related.rk.valid rfl rfl).2
    obtain ⟨w, _, meaning⟩ := ordered.spends.atLeft found
    exact ⟨row, atRow, related, ⟨related.cv.external, related.rk.external⟩, ⟨w, meaning⟩,
      signatures.authorization _ _ _ related.rk.valid signed⟩
  · intro index i found
    obtain ⟨row, atRow, related, _⟩ := inputs.outputAt found
    obtain ⟨w, _, meaning⟩ := ordered.outputs.atLeft found
    exact ⟨row, atRow, related, ⟨related.cv.external, related.ephemeral.external⟩, w, meaning⟩
  · have key := inputs.binding_wellFormed Jubjub.laws
    exact signatures.binding _ _ _ key (sound.binding queued validated plan.bindingKey plan.message key rfl rfl)

end Zcash.Validation.Historical.SaplingV4

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Pools.Sapling.Statement SaplingCircuit
open SaplingAuthorization (Rows)

theorem AcceptedV4SaplingUse.circuitHiddenBalance {sha hash before raw time result ordinal tx view source receipt plan
    system} {s : Selection system}
    (use : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (c : Correspondence s.artifact) (setup : s.Setup) {r native alg red}
    (events : SaplingV4.CircuitBalanceEvents s c r native alg red ⟨source, receipt, plan⟩)
    (checked : CheckedRows s plan source.circuitProofBytes) :
    ∃ a, r.assignments ⟨source, receipt, plan⟩ = some a ∧ SatisfiedRows s.artifact plan a ∧
      SaplingV4.HiddenBalance (SaplingV4.BalanceModel.ofCircuit c r native) alg red ⟨source, receipt, plan⟩ (c.project a) := by
  obtain ⟨a, rawReturn, satisfied, ordered⟩ := use.circuitOrdered c setup events.extract checked
  have verified := use.verifiedProofs events.adapter events.sound
  obtain ⟨queued, validated⟩ := use.operations events.adapter
  have statements := SaplingV4.circuitStatements use.inputs queued validated events.sound events.signatures ordered
  obtain ⟨k, pk, cleared⟩ := events.binding statements.binding
  have paired := events.associate a k rawReturn pk
  let w := c.project a
  have key : plan.bindingKey = Coordinates.group.commitInt (residual w.spends w.outputs source.balance)
      (totalRandomness w.spends w.outputs) := by
    rw [use.inputs.binding, ordered.openings.1, ordered.openings.2, bindingKey_residual Jubjub.laws]
  have modular : residual w.spends w.outputs source.balance % (jubjubR : Int) = 0 := by
    by_contra nonzero
    exact events.security a k rawReturn pk paired (distinctOpenings_of_nonzero Jubjub.laws _ _ _ _ key k cleared nonzero)
  obtain ⟨spends, outputs, signed⟩ := use.original.ranges
  rw [use.inputs.spends.lengths, ordered.spends.lengths] at spends
  rw [use.inputs.outputs.lengths, ordered.outputs.lengths] at outputs
  have zero := residual_eq_zero_of_mod _ _ _ spends outputs signed modular
  refine ⟨a, rawReturn, satisfied, verified, statements, ordered, BalanceReturns.projected rawReturn,
    ⟨k, pk, paired, cleared⟩, key, ?_, modular, (Int.sub_eq_zero.mp zero).symm⟩
  rw [key]
  exact Jubjub.laws.commitSubgroup _ _

end Zcash.Validation.Historical.UtxoProvenance
