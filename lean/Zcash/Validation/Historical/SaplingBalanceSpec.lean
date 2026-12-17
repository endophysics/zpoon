module

public import Zcash.Validation.Historical.SaplingPlanSpec
public import Zcash.Pools.Sapling.Statement.Balance

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Pools.Sapling.Statement Zcash.Primitives.Historical

structure Witnesses where
  spends : List SpendWitness
  outputs : List OutputWitness

def Witnesses.net (w : Witnesses) : Int := totalNet w.spends w.outputs

structure Ordered (g : GroupOps) (p : Primitives) (plan : Plan) (w : Witnesses) : Prop where
  spends : Rows (SpendMeaning g p) plan.spends w.spends
  outputs : Rows (OutputMeaning g p) plan.outputs w.outputs

/-- The occurrence includes the original buffer, format, interval, ordinal, job and
previous outputs. The plan carries the represented instances, key and digest;
the exact receipt batch carries proof/signature bytes and verification-key IDs.
The accepted-use theorem fixes all these fields, including the generator. -/
structure Transcript where
  source : Occurrence
  receipt : Receipt
  plan : Plan
  batch : SaplingBatch
  generator : Point

/-- Consequences of batch soundness, not separately executed verifier calls. -/
structure VerifiedProofs (alg : Algorithms) (t : Transcript) : Prop where
  spend : ∀ (index : Nat) (i : SpendInputs), t.plan.spends[index]? = some i →
    ∃ call, t.batch.spends[index]? = some call ∧ call.inputs = i.instanceValues.map Fin.val ∧
      alg.spendProof spendKey i.instanceValues call.proof
  output : ∀ (index : Nat) (i : OutputInputs), t.plan.outputs[index]? = some i →
    ∃ call, t.batch.outputs[index]? = some call ∧ call.inputs = i.instanceValues.map Fin.val ∧
      alg.outputProof outputKey i.instanceValues call.proof

/-- One run's partial returns, not witness selection from mathematical existence.
These are mathematical resources, never arguments to a validator. -/
structure Extraction where
  proofs : Transcript → Option Witnesses
  binding : Transcript → Option (Fin jubjubR)
  paired : Transcript → Witnesses → Fin jubjubR → Prop

structure Returned (e : Extraction) (t : Transcript) (w : Witnesses) (k : Fin jubjubR) : Prop where
  proofs : e.proofs t = some w
  binding : e.binding t = some k
  associated : e.paired t w k

/-- Successful extraction for these verified proofs and this cofactored signature.
In particular validity alone does not give a discrete logarithm. -/
structure FiniteExtraction (g : GroupOps) (p : Primitives) (red : RedJubjubPrimitives)
    (alg : Algorithms) (e : Extraction) (t : Transcript) : Prop where
  proofs : VerifiedProofs alg t → ∃ w, e.proofs t = some w ∧ Ordered g p t.plan w
  binding : RedJubjub.Valid g red t.generator t.plan.bindingKey t.plan.message t.batch.bindingSignature →
    ∃ k, e.binding t = some k ∧
      g.scale 8 t.plan.bindingKey = g.scale 8 (g.scale (Int.ofNat k.val) t.generator)
  associate : ∀ w k, e.proofs t = some w → e.binding t = some k → e.paired t w k

/-- Only the single returned pair for this transcript, never arbitrary
mathematical Pedersen openings of this key. -/
def NoEquivocation (g : GroupOps) (e : Extraction) (t : Transcript) : Prop :=
  ∀ w k, Returned e t w k → ¬ DistinctValueOpenings g t.plan.bindingKey
    (residual w.spends w.outputs t.source.balance) (totalRandomness w.spends w.outputs) k

structure BalanceModel where
  primitives : Primitives
  red : RedJubjubPrimitives
  findGroupHash : String → String → Point
  native : Native
  algorithms : Algorithms
  extraction : Extraction

structure BalanceModel.Protocol (model : BalanceModel) (g : GroupOps) : Prop where
  group : GroupLaws g
  bases : model.primitives.ProtocolBases g model.findGroupHash
  domains : model.primitives.DomainLaws g
  verifier : VerifierMeaning g model.algorithms model.primitives model.red

/-- Finite hypotheses for one batch, with no balance, range or installation law. -/
structure BalanceModel.Events (model : BalanceModel) (g : GroupOps) (t : Transcript) : Prop where
  adapter : AdapterMeaning model.native t.receipt
  sound : BatchSound model.native model.algorithms t.source.job t.batch
  extraction : FiniteExtraction g model.primitives model.red model.algorithms model.extraction t
  security : NoEquivocation g model.extraction t

end Zcash.Validation.Historical.SaplingAuthorization
