module

public import Zcash.Validation.Historical.SaplingPlanSpec
public import Zcash.Transaction.SignatureDigest.V4.Spec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingV4

open Zcash.Encoding.Fields Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256
open Zcash.Upgrades.Historical
open SaplingAuthorization (Rows Represented Fields Plan)
open Zcash.Network.Historical (activeAt)

/-- The original consensus domains straddle NU5. The selected strict decoder
can attest to compatible successes before NU5, but not to a rejection in the
legacy-only part of the decoding language. -/
inductive SignaturePolicy where
  | legacy | canonical
  deriving DecidableEq

def signaturePolicyAt (prepared : Prepared) : SignaturePolicy :=
  if activeAt prepared.before.profile.consensus.activations.nu5 (prepared.before.height + 1)
    then .canonical else .legacy

/-- V4 retains the original buffer and a distinct anchor in each Spend. It has
no Orchard component and no resolved previous-output input to ZIP 243. -/
structure Occurrence where
  job : Job
  transaction : Zcash.Transaction.V4.View
  era : Era
  policy : SignaturePolicy
  bindingSig : Span

def Occurrence.balance (source : Occurrence) : Int := source.transaction.saplingBalance

def Occurrence.balanceSpan (source : Occurrence) : Span := source.transaction.balanceSpan

def Occurrence.bindingSignature (source : Occurrence) : ByteArray :=
  source.bindingSig.extract source.transaction.bytes

def Occurrence.branchId (source : Occurrence) : Nat := Zcash.Upgrades.Historical.branchId source.era

def Occurrence.context (source : Occurrence) : Zcash.Transaction.SignatureDigest.Context :=
  ⟨UInt32.ofNat source.branchId, 1, .noTransparentInput⟩

/-- The local selection contract. `Original` also requires the independent
wire grammar at this occurrence. The mixed preparation/receipt relations
supply the provenance of the projection and of the supplied job. -/
structure Occurrence.Selected (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (source : Occurrence) : Prop where
  indexed : projection.view.transactions[source.job.txIndex]? = some (.v4 source.transaction)
  job : source.job = semanticBaseJob prepared.before prepared.block .sapling source.job.txIndex 0
    [] ByteArray.empty ByteArray.empty [] none
  blockHash : prepared.block.hash = projection.block.hash
  rawSha256 : prepared.block.rawSha256 = projection.block.rawSha256
  deployment : eraAt prepared.before.profile.consensus (prepared.before.height + 1) = some source.era
  era : source.era = prepared.era
  policy : source.policy = signaturePolicyAt prepared
  format : Zcash.Transaction.V4.SelectsV4 source.transaction.version source.transaction.groupId
  admitted : prepared.effective.format.acceptsVersion source.transaction.version.raw
    source.transaction.version.overwintered source.transaction.groupId.toNat 0 = true
  nonempty : 0 < source.transaction.spends.length + source.transaction.saplingOutputs.length
  signature : source.transaction.bindingSig = some source.bindingSig

structure Occurrence.Original (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (raw : ByteArray) (source : Occurrence) : Prop extends Occurrence.Selected prepared projection source where
  wire : Zcash.Transaction.V4.ViewWireSpec source.transaction.cursor source.transaction source.transaction.next
  bytes : source.transaction.bytes = raw

structure SpendSource (g : GroupOps) (view : WireV4.Spend.View) (i : SpendInputs) : Prop where
  anchor : decodeBase view.anchor = some i.anchor
  cv : Represented g view.cv i.cv
  nullifier : i.nullifier = view.nullifier
  rk : Represented g view.rk i.rk

structure OutputSource (g : GroupOps) (view : WireV4.Output.View) (i : OutputInputs) : Prop where
  cv : Represented g view.cv i.cv
  cmu : decodeBase view.cmu = some i.cmu
  ephemeral : Represented g view.ephemeralKey i.ephemeralKey

structure SourceFields (g : GroupOps) (source : Occurrence) (plan : Fields) : Prop where
  spends : Rows (SpendSource g) source.transaction.spends plan.spends
  outputs : Rows (OutputSource g) source.transaction.saplingOutputs plan.outputs
  binding : plan.bindingKey = g.bindingKey (plan.spends.map (·.cv)) (plan.outputs.map (·.cv)) source.balance

structure SourcePlan (g : GroupOps) (hash : Interpretation) (source : Occurrence) (plan : Plan) : Prop
    extends SourceFields g source plan.toFields where
  message : Zcash.Transaction.SignatureDigest.V4.DigestSpec hash source.transaction source.context plan.message

/-- Domain hypotheses express only representation. There is no batch, proof
validity, binding key, or signature-validity assumption. -/
structure Domain (g : GroupOps) (source : Occurrence) : Prop where
  spends : ∀ s ∈ source.transaction.spends, ∃ i, SpendSource g s i
  outputs : ∀ o ∈ source.transaction.saplingOutputs, ∃ i, OutputSource g o i

end Zcash.Validation.Historical.SaplingV4
