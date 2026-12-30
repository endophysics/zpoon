module

public import Zcash.Pools.Orchard.Statement.Balance
public import Zcash.Validation.Historical.MixedBlockProjectionSpec
public import Zcash.Validation.Historical.NativeSpec
public import Zcash.Validation.Historical.V5SignatureDigestSpec
public import Zcash.Validation.Historical.V6SignatureDigestSpec

@[expose] public section

namespace Zcash.Validation.Historical.ActionAuthorization

open Zcash.Types Zcash.Encoding.Fields Zcash.Upgrades.Historical
open Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (Bundle CircuitRevision)
open Zcash.Primitives.Blake2b256 (Digest Interpretation)

abbrev ActionView := Zcash.Pools.Orchard.WireV5.Action.View

inductive DecoderFailure where
  | unavailable | resource | operational
  deriving DecidableEq, Repr

/-- `ok none` means the input is not a canonical represented point. An
unavailable or failed primitive cannot report malformed consensus input. -/
abbrev PointDecoder := Hash32 → Except DecoderFailure (Option Point)

def FaithfulPointDecoder (decoder : PointDecoder) : Prop :=
  ∀ bytes point, decoder bytes = .ok (some point) ↔ Point.Decodes bytes point

/-- The two source owners share an Action protocol, not an occurrence or job. -/
inductive Pool where
  | orchard | ironwood
  deriving DecidableEq, BEq

namespace Pool

def jobKind : Pool → JobKind
  | .orchard => .orchardVerify
  | .ironwood => .ironwoodVerify

def projected : Pool → Transaction → Option Bundle
  | .orchard => Transaction.orchard
  | .ironwood => Transaction.ironwood

/-- Key selection depends on the selected era, not the transaction version. -/
def revision (pool : Pool) (era : Era) : Option CircuitRevision :=
  match pool with
  | .orchard => era.orchardCircuit
  | .ironwood => if era.hasIronwood then some .postNu63 else none

def rawFlagsBound : Pool → Nat
  | .orchard => 4
  | .ironwood => 8

/-- A pre-NU6.3 zero reserved bit is not an input and does not disable
cross-address transfers. Post-NU6.3 Orchard is always restricted. -/
def crossAddress (pool : Pool) (revision : CircuitRevision) (flags : UInt8) : Option Bool :=
  match revision, pool with
  | .postNu63, .orchard => some true
  | .postNu63, .ironwood => some (!V6Projection.Body.enableCrossAddress flags)
  | _, _ => none

end Pool

/-- Only the original modern formats can supply these obligations. -/
inductive TxView where
  | v5 (view : Zcash.Transaction.V5.View)
  | v6 (view : Zcash.Transaction.V6.View)

namespace TxView

def supported : TxView → Zcash.Transaction.Supported.View
  | .v5 view => .v5 view
  | .v6 view => .v6 view

def bytes : TxView → ByteArray
  | .v5 view => view.bytes
  | .v6 view => view.bytes

def span : TxView → Span
  | .v5 view => view.span
  | .v6 view => view.span

def branch : TxView → Nat
  | .v5 view => view.branchId.toNat
  | .v6 view => view.branchId.toNat

def region : TxView → Pool → Option Zcash.Pools.Orchard.WireV5.View
  | .v5 view, .orchard => some view.orchard
  | .v5 _, .ironwood => none
  | .v6 view, .orchard => some view.orchard
  | .v6 view, .ironwood => some view.ironwood

def EraAllowed (view : TxView) (era : Era) : Prop :=
  match view with
  | .v5 _ => era.hasOrchard = true
  | .v6 _ => era.hasIronwood = true

def Wire : TxView → Prop
  | .v5 view => Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next
  | .v6 view => Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next

def DigestDomain (view : TxView) (previous : List Output) : Prop :=
  match view with
  | .v5 view => Zcash.Transaction.SignatureDigest.V5.ContextValid view
      (V5SignatureDigest.shieldedContext previous)
  | .v6 view => Zcash.Transaction.SignatureDigest.V6.ContextValid view
      (V6SignatureDigest.shieldedContext previous)

/-- Consensus verification uses the core shielded target, including coinbase
and dummy Action signatures. Caller-facing signing eligibility is unrelated. -/
def CommonMessage (hash : Interpretation) (view : TxView) (previous : List Output)
    (message : Digest) : Prop :=
  match view with
  | .v5 view => Zcash.Transaction.SignatureDigest.V5.DigestSpec hash view
      (V5SignatureDigest.shieldedContext previous) ⟨message⟩
  | .v6 view => Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
      (V6SignatureDigest.shieldedContext previous) ⟨message⟩

end TxView

/-- The selected wire region shared by historical and mixed-format owners.
Neither owner needs to manufacture the other's job identity. -/
structure BundleSource where
  pool : Pool
  revision : CircuitRevision
  transaction : TxView
  component : Zcash.Pools.Orchard.WireV5.View
  tail : Zcash.Pools.Orchard.WireV5.Tail.View

def BundleSource.proofBytes (source : BundleSource) : ByteArray :=
  source.tail.proof.extract source.transaction.bytes

def BundleSource.bindingSignature (source : BundleSource) : ByteArray :=
  source.tail.bindingSig.extract source.transaction.bytes

/-- A present component retains its view and tail, not copied proof/ciphertext
payloads. The enclosing job supplies the ordinal and the actual context. -/
structure Occurrence where
  job : Job
  pool : Pool
  revision : CircuitRevision
  transaction : TxView
  component : Zcash.Pools.Orchard.WireV5.View
  tail : Zcash.Pools.Orchard.WireV5.Tail.View

namespace Occurrence

def bundle (source : Occurrence) : BundleSource :=
  ⟨source.pool, source.revision, source.transaction, source.component, source.tail⟩

def proofBytes (source : Occurrence) : ByteArray :=
  source.tail.proof.extract source.transaction.bytes

def bindingSignature (source : Occurrence) : ByteArray :=
  source.tail.bindingSig.extract source.transaction.bytes

/-- Context and framing for one present, admitted bundle. The independent
wire relations own canonical CompactSize framing and the aggregate proof span.
Proof-size applicability is era-dependent; old noncanonical sizes are retained. -/
structure Selected (source : Occurrence) (prepared : Prepared) : Prop where
  kind : source.job.kind = source.pool.jobKind
  bound : BoundNativeJob prepared source.job
  context : prepared.scriptContexts[source.job.txIndex]? = some source.job.previousOutputs
  revision : source.pool.revision prepared.era = some source.revision
  era : source.transaction.EraAllowed prepared.era
  branch : source.transaction.branch = branchId prepared.era
  region : source.transaction.region source.pool = some source.component
  tail : source.component.tail = some source.tail
  size : 0 < source.component.actions.length ∧ source.component.actions.length < 2 ^ 16
  flags : source.tail.flags.toNat < source.pool.rawFlagsBound
  proofSize : source.revision ≠ .insecurePreNu62 →
    Zcash.Pools.Orchard.Historical.SourceProofLength source.component.actions.length source.tail.proof.length

/-- Full original identity. Equal views or messages do not erase the enclosing
transaction ordinal, exact block, pool or separately selected previous outputs. -/
structure Original (source : Occurrence) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) (raw : ByteArray) : Prop where
  selected : source.Selected prepared
  block : projection.block = prepared.block
  original : projection.view.transactions[source.job.txIndex]? = some source.transaction.supported
  bytes : source.transaction.bytes = raw
  wire : source.transaction.Wire
  projected : ∃ tx bundle, prepared.block.transactions[source.job.txIndex]? = some tx ∧
    source.pool.projected tx = some bundle ∧ bundle.valueBalance = source.tail.balance ∧
    bundle.actions.length = source.component.actions.length ∧ bundle.anchor = source.tail.anchor

end Occurrence

/-- The ephemeral point is an encoding obligation, not a circuit input. -/
structure ActionUse where
  action : Zcash.Pools.Orchard.WireV5.Action.View
  signature : Span
  inputs : PublicInputs
  ephemeral : Point

/-- Exact association of a typed row with one original Action and signature. -/
structure SourceAction (anchor : BaseField) (flags : UInt8) (restriction : Option Bool)
    (action : Zcash.Pools.Orchard.WireV5.Action.View) (signature : Span) (use : ActionUse) : Prop where
  actionAt : use.action = action
  signatureAt : use.signature = signature
  anchor : use.inputs.anchor = anchor
  cv : Point.Decodes action.cv use.inputs.cv
  nullifier : decodeBase action.nullifier = some use.inputs.nullifier
  rk : Point.Decodes action.rk use.inputs.rk
  rkNonidentity : use.inputs.rk ≠ .identity
  cmx : decodeBase action.cmx = some use.inputs.cmx
  ephemeral : Point.Decodes action.ephemeralKey use.ephemeral
  ephemeralNonidentity : use.ephemeral ≠ .identity
  spend : use.inputs.enableSpends = V6Projection.Body.enableSpends flags
  output : use.inputs.enableOutputs = V6Projection.Body.enableOutputs flags
  crossAddress : use.inputs.disableCrossAddress = restriction

/-- The protocol-order logical row, stated independently of the executable
instance list. The legacy SDK's private zero padding is not a source input. -/
def SourceInstance (i : PublicInputs) (row : List BaseField) : Prop :=
  let common := [i.anchor, i.cv.coordinates.1, i.cv.coordinates.2, i.nullifier,
    i.rk.coordinates.1, i.rk.coordinates.2, i.cmx,
    flagField i.enableSpends, flagField i.enableOutputs]
  match i.disableCrossAddress with
  | none => row = common
  | some restricted => row = common ++ [flagField restricted]

/-- A simultaneous ordered traversal: unlike a truncated zip, this excludes
surplus or missing rows in any of the three inventories. -/
def SourceRows (anchor : BaseField) (flags : UInt8) (restriction : Option Bool) :
    List Zcash.Pools.Orchard.WireV5.Action.View → List Span → List ActionUse → Prop
  | [], [], [] => True
  | action :: actions, signature :: signatures, use :: uses =>
      SourceAction anchor flags restriction action signature use ∧
        SourceRows anchor flags restriction actions signatures uses
  | _, _, _ => False

structure Plan where
  anchor : BaseField
  actions : List ActionUse
  message : Digest
  bindingKey : Point

def Plan.instances (plan : Plan) : List (List BaseField) :=
  plan.actions.map fun use => use.inputs.instanceValues

def Plan.commitments (plan : Plan) : List Point := plan.actions.map (·.inputs.cv)

/-- Direct readback of the typed fields and the selected pool's signed fold,
independent of how the common message is computed. -/
structure BundlePlanFields (group : GroupOps) (source : BundleSource) (plan : Plan) : Prop where
  anchor : decodeBase source.tail.anchor = some plan.anchor
  rows : SourceRows plan.anchor source.tail.flags
    (source.pool.crossAddress source.revision source.tail.flags)
    source.component.actions source.tail.actionSigs plan.actions
  bindingKey : plan.bindingKey = group.bindingKey plan.commitments source.tail.balance

structure SourcePlanFields (group : GroupOps) (source : Occurrence) (plan : Plan) : Prop where
  anchor : decodeBase source.tail.anchor = some plan.anchor
  rows : SourceRows plan.anchor source.tail.flags
    (source.pool.crossAddress source.revision source.tail.flags)
    source.component.actions source.tail.actionSigs plan.actions
  bindingKey : plan.bindingKey = group.bindingKey plan.commitments source.tail.balance

structure SourcePlan (group : GroupOps) (hash : Interpretation) (source : Occurrence) (plan : Plan) :
    Prop extends SourcePlanFields group source plan where
  message : source.transaction.CommonMessage hash source.job.previousOutputs plan.message

/-- Completeness requires representable source inputs and a working truthful
decoder, not a proof, authentic signature, or the end result of verification. -/
structure ActionDomain (action : ActionView) : Prop where
  nullifier : action.nullifier.value < pallasQ
  cmx : action.cmx.value < pallasQ
  cv : ∃ cv, Point.Decodes action.cv cv
  rk : ∃ rk, Point.Decodes action.rk rk ∧ rk ≠ .identity
  ephemeral : ∃ epk, Point.Decodes action.ephemeralKey epk ∧ epk ≠ .identity

structure PlanDomain (source : Occurrence) : Prop where
  anchor : source.tail.anchor.value < pallasQ
  signatures : source.component.actions.length = source.tail.actionSigs.length
  actions : ∀ action ∈ source.component.actions, ActionDomain action
  digest : source.transaction.DigestDomain source.job.previousOutputs

/-- Three distinct verification roles. No operation here asserts an Action
witness, a binding zero opening, or an accounting equation. -/
structure Algorithms where
  aggregateProof : CircuitRevision → List (List BaseField) → ByteArray → Prop
  spendSignature : Point → Digest → ByteArray → Prop
  bindingSignature : Point → Digest → ByteArray → Prop

structure Verification (algorithms : Algorithms) (source : Occurrence) (plan : Plan) : Prop where
  aggregate : algorithms.aggregateProof source.revision plan.instances source.proofBytes
  spends : ∀ use ∈ plan.actions, algorithms.spendSignature use.inputs.rk plan.message
    (use.signature.extract source.transaction.bytes)
  binding : algorithms.bindingSignature plan.bindingKey plan.message source.bindingSignature

/-- The selected support/extraction and commitment-security premises for one
exact aggregate-proof and binding-signature transcript. Returned resources
are explicitly marked; the no-equivocation clause does not range over
arbitrary openings abstractly admitted by a Pedersen group. -/
structure FiniteExtraction (group : GroupOps) (primitives : Primitives) (algorithms : Algorithms)
    (source : Occurrence) (plan : Plan) (transcript : Transcript) where
  protocolBases : primitives.ProtocolBases group
  actionReturned : List AuxiliaryInputs → Prop
  bindingReturned : ZeroOpening group plan.bindingKey → Prop
  paired : Transcript → Point → Hash32 → CommitmentOpening → CommitmentOpening → Prop
  supported : KnowledgeRevision source.revision
  actionProof : algorithms.aggregateProof source.revision plan.instances source.proofBytes →
    ∃ witnesses, actionReturned witnesses ∧ OrderedActions
      (ActionRelation group primitives source.revision) (plan.actions.map (·.inputs)) witnesses
  bindingSignature : algorithms.bindingSignature plan.bindingKey plan.message source.bindingSignature →
    ∃ zero, bindingReturned zero
  associate : ∀ witnesses zero, actionReturned witnesses → bindingReturned zero →
    paired transcript plan.bindingKey (Hash32.ofWireBytes32 plan.message.val plan.message.property)
      (residualOpening witnesses source.tail.balance) zero.opening
  commitmentSecurity : TranscriptNoEquivocation group paired transcript plan.bindingKey
    (Hash32.ofWireBytes32 plan.message.val plan.message.property)

/-- The absent case has no authorization or witness list. A present bundle
with zero balance is represented by `present` and still has its own witnesses. -/
inductive PoolNet (group : GroupOps) (primitives : Primitives) (pool : Pool) (tx : Transaction) : Int → Prop where
  | absent (noBundle : pool.projected tx = none) : PoolNet group primitives pool tx 0
  | present {source : Occurrence} {plan : Plan} {bundle : Zcash.Pools.Orchard.Historical.Bundle}
      {witnesses : List AuxiliaryInputs} (projected : pool.projected tx = some bundle)
      (sourcePool : source.pool = pool) (serialized : bundle.valueBalance = source.tail.balance)
      (ordered : OrderedActions (ActionRelation group primitives source.revision)
        (plan.actions.map (·.inputs)) witnesses) (balance : source.tail.balance = totalNet witnesses) :
      PoolNet group primitives pool tx (totalNet witnesses)

end Zcash.Validation.Historical.ActionAuthorization
