module

public import Zcash.Chain.Historical.SaplingLifecycle.V4Creator

@[expose] public section

namespace Zcash.Validation.Historical.SaplingV4

open Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Historical
open SaplingAuthorization (Algorithms Ordered Witnesses)

/-- The extra resources for the spender. The proof extractor is still the
proof-only one, so the creator interface does not depend on these fields. -/
structure BalanceModel extends ProofModel where
  binding : Transcript → Option (Fin jubjubR)
  paired : Transcript → Witnesses → Fin jubjubR → Prop

structure BalanceEvents (model : BalanceModel) (alg : Algorithms) (red : RedJubjubPrimitives)
    (t : Transcript) : Prop extends ProofEvents model.toProofModel alg t where
  meaning : VerifierMeaning Coordinates.group alg Concrete.primitives red t.source.policy
  binding : SignatureValid t.source.policy Coordinates.group red Coordinates.group.randomnessBase
      t.plan.bindingKey t.plan.message t.batch.bindingSignature →
    ∃ k, model.binding t = some k ∧
      Coordinates.group.scale 8 t.plan.bindingKey = Coordinates.group.scale 8
        (Coordinates.group.scale (Int.ofNat k.val) Coordinates.group.randomnessBase)
  associate : ∀ w k, model.proofs t = some w → model.binding t = some k → model.paired t w k
  security : ∀ w k, model.proofs t = some w → model.binding t = some k → model.paired t w k →
    ¬ DistinctValueOpenings Coordinates.group t.plan.bindingKey
      (residual w.spends w.outputs t.source.balance) (totalRandomness w.spends w.outputs) k

/-- The integer balance and the indexed witnesses come from the same returns
on the exact V4 transcript. There is no separate amount or opening premise. -/
structure HiddenBalance (model : BalanceModel) (alg : Algorithms) (red : RedJubjubPrimitives)
    (t : Transcript) (w : Witnesses) : Prop where
  verified : VerifiedProofs alg t
  statements : Statements Coordinates.group Concrete.primitives red t.source t.plan
  ordered : Ordered Coordinates.group Concrete.primitives t.plan w
  extracted : model.proofs t = some w
  bindingReturn : ∃ k, model.binding t = some k ∧ model.paired t w k ∧
    Coordinates.group.scale 8 t.plan.bindingKey = Coordinates.group.scale 8
      (Coordinates.group.scale (Int.ofNat k.val) Coordinates.group.randomnessBase)
  key : t.plan.bindingKey = Coordinates.group.commitInt (residual w.spends w.outputs t.source.balance)
    (totalRandomness w.spends w.outputs)
  subgroup : Coordinates.group.InSubgroup t.plan.bindingKey
  modular : residual w.spends w.outputs t.source.balance % (jubjubR : Int) = 0
  balance : t.source.balance = w.net

end Zcash.Validation.Historical.SaplingV4

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open SaplingAuthorization (Witnesses Plan Ordered)

/-- The original admitted V4 grammar supplies the signed and count bounds;
the separate finite extraction and binding event supply the exact integer
consequence for that occurrence, not a global property of earlier proofs. -/
theorem AcceptedV4SaplingUse.hiddenBalance {sha hash before raw time result ordinal tx view source receipt plan model alg red}
    (use : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (events : SaplingV4.BalanceEvents model alg red ⟨source, receipt, plan⟩) :
    ∃ w, SaplingV4.HiddenBalance model alg red ⟨source, receipt, plan⟩ w := by
  have verified := use.verifiedProofs events.adapter events.sound
  obtain ⟨queued, validated⟩ := use.operations events.adapter
  have statements := SaplingV4.statements_of_batch use.inputs queued validated events.sound Jubjub.laws events.meaning
  obtain ⟨w, pw, ordered⟩ := events.extraction verified
  obtain ⟨k, pk, cleared⟩ := events.binding statements.binding
  have paired := events.associate w k pw pk
  have key : plan.bindingKey = Coordinates.group.commitInt (residual w.spends w.outputs source.balance)
      (totalRandomness w.spends w.outputs) := by
    rw [use.inputs.binding, ordered.openings.1, ordered.openings.2, bindingKey_residual Jubjub.laws]
  have modular : residual w.spends w.outputs source.balance % (jubjubR : Int) = 0 := by
    by_contra nonzero
    exact events.security w k pw pk paired (distinctOpenings_of_nonzero Jubjub.laws _ _ _ _ key k cleared nonzero)
  obtain ⟨spends, outputs, signed⟩ := use.original.ranges
  rw [use.inputs.spends.lengths, ordered.spends.lengths] at spends
  rw [use.inputs.outputs.lengths, ordered.outputs.lengths] at outputs
  have zero := residual_eq_zero_of_mod _ _ _ spends outputs signed modular
  refine ⟨w, verified, statements, ordered, pw, ⟨k, pk, paired, cleared⟩, key, ?_, modular, (Int.sub_eq_zero.mp zero).symm⟩
  rw [key]
  exact Jubjub.laws.commitSubgroup _ _

end Zcash.Validation.Historical.UtxoProvenance
