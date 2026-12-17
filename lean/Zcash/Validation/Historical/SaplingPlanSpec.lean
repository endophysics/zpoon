module

public import Zcash.Validation.Historical.SaplingAuthorizationSpec
public import Zcash.Pools.Sapling.Statement.Spec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Types Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256 (Interpretation Digest)

/-- SHA-256 of the uncompressed Bellman verification keys in the pinned
bundled parameter files. The IC vectors have lengths eight and six. -/
def spendKey : String := "e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869"
def outputKey : String := "d7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c"

def format : ActionAuthorization.TxView → Nat
  | .v5 _ => 5
  | .v6 _ => 6

/-- Ordered and exhaustive, including equal-valued descriptions. -/
inductive Rows (R : α → β → Prop) : List α → List β → Prop where
  | nil : Rows R [] []
  | cons : R x y → Rows R xs ys → Rows R (x :: xs) (y :: ys)

structure Represented (g : GroupOps) (raw : Hash32) (point : Point) : Prop where
  encoding : point.Decodes raw
  valid : point.WellFormed
  external : g.nonSmall point = true

structure SpendSource (g : GroupOps) (anchor : Option Hash32) (view : WireV5.Spend.View)
    (i : SpendInputs) : Prop where
  shared : anchor.bind decodeBase = some i.anchor
  cv : Represented g view.cv i.cv
  nullifier : i.nullifier = view.nullifier
  rk : Represented g view.rk i.rk

structure OutputSource (g : GroupOps) (view : WireV5.Output.View) (i : OutputInputs) : Prop where
  cv : Represented g view.cv i.cv
  cmu : decodeBase view.cmu = some i.cmu
  ephemeral : Represented g view.ephemeralKey i.ephemeralKey

/-- Proofs and signatures remain in the occurrence. In particular no
wallet-signing eligibility filter can remove a binding call. -/
structure Fields where
  spends : List SpendInputs
  outputs : List OutputInputs
  bindingKey : Point

structure Plan extends Fields where
  message : Digest

structure SourceFields (g : GroupOps) (source : Occurrence) (plan : Fields) : Prop where
  spends : Rows (SpendSource g (source.component.anchor.map Prod.fst)) source.component.spends plan.spends
  outputs : Rows (OutputSource g) source.component.outputs plan.outputs
  binding : plan.bindingKey = g.bindingKey (plan.spends.map (·.cv)) (plan.outputs.map (·.cv)) source.balance

structure SourcePlan (g : GroupOps) (hash : Interpretation) (source : Occurrence) (plan : Plan) : Prop
    extends SourceFields g source plan.toFields where
  message : source.transaction.CommonMessage hash source.job.previousOutputs plan.message

/-- Representation and context prerequisites only. In particular neither
proof validity, a provider verdict nor an alleged binding key is a premise. -/
structure Domain (g : GroupOps) (source : Occurrence) : Prop where
  spends : ∀ s ∈ source.component.spends, ∃ i, SpendSource g (source.component.anchor.map Prod.fst) s i
  outputs : ∀ o ∈ source.component.outputs, ∃ i, OutputSource g o i
  digest : source.transaction.DigestDomain source.job.previousOutputs

/-- Interpret the concrete queue and the randomized validation separately.
Neither relation is defined as knowledge of hidden openings. -/
structure Native where
  queued : Job → SaplingBatch → Prop
  validated : Job → SaplingBatch → Prop

/-- Truth of the first-party adapter and correspondence of the private SDK
constructors, for this one associated receipt. No existence of a source plan
or statement witness is assumed here. -/
def AdapterMeaning (native : Native) (receipt : Receipt) : Prop :=
  ∀ batch, receipt.saplingAuthorization = some batch → receipt.ok = true →
    native.queued receipt.job batch ∧ native.validated receipt.job batch

structure Algorithms where
  spendProof : String → List BaseField → ByteArray → Prop
  outputProof : String → List BaseField → ByteArray → Prop
  spendAuthorization : Point → Digest → ByteArray → Prop
  bindingAuthorization : Point → Digest → ByteArray → Prop

/-- The probability-of-error assumption for *one* randomized batch, not a
claim that per-description verdicts are observable. The typed pairing here
has no access to the block, source spans, historical DTO, or the plan. -/
structure BatchSound (native : Native) (alg : Algorithms) (job : Job) (b : SaplingBatch) : Prop where
  spend : native.queued job b → native.validated job b →
    ∀ (index : Nat) (row : SaplingSpendCall) (i : SpendInputs) (m : Digest), b.spends[index]? = some row →
      row.inputs = i.instanceValues.map Fin.val → i.rk.WellFormed → row.rk = i.rk.representation → b.sighash = m.val →
      alg.spendProof b.spendKeySha256 i.instanceValues row.proof ∧ alg.spendAuthorization i.rk m row.signature
  output : native.queued job b → native.validated job b →
    ∀ (index : Nat) (row : SaplingOutputCall) (i : OutputInputs), b.outputs[index]? = some row →
      row.inputs = i.instanceValues.map Fin.val → alg.outputProof b.outputKeySha256 i.instanceValues row.proof
  binding : native.queued job b → native.validated job b →
    ∀ (key : Point) (m : Digest), key.WellFormed → b.bindingKey = key.representation → b.sighash = m.val →
      alg.bindingAuthorization key m b.bindingSignature

/-- Two distinct setup/circuit interpretations and two distinct signature
roles. Only used after exact source-to-call association and batch soundness.
No extraction from a binding signature, integer balance, or path-history law. -/
structure VerifierMeaning (g : GroupOps) (alg : Algorithms) (p : Primitives) (red : RedJubjubPrimitives) : Prop where
  spend : ∀ (i : SpendInputs) proof, i.Domain → i.Admitted g →
    alg.spendProof spendKey i.instanceValues proof → ∃ w, SpendMeaning g p i w
  output : ∀ (i : OutputInputs) proof, i.Domain → i.Admitted g →
    alg.outputProof outputKey i.instanceValues proof → ∃ w, OutputMeaning g p i w
  authorization : ∀ (key : Point) m sig, key.WellFormed → alg.spendAuthorization key m sig →
    RedJubjub.SpendValid g red key m sig
  binding : ∀ (key : Point) m sig, key.WellFormed → alg.bindingAuthorization key m sig →
    RedJubjub.BindingValid g red key m sig

structure Statements (g : GroupOps) (p : Primitives) (red : RedJubjubPrimitives) (raw : ByteArray)
    (source : Occurrence) (plan : Plan) : Prop where
  spend : ∀ (index : Nat) (i : SpendInputs), plan.spends[index]? = some i →
    ∃ (proof signature : Zcash.Encoding.Fields.Span), source.component.spendProofs[index]? = some proof ∧
      source.component.spendAuthSigs[index]? = some signature ∧ i.Admitted g ∧
      (∃ w, SpendMeaning g p i w) ∧ RedJubjub.SpendValid g red i.rk plan.message (signature.extract raw)
  output : ∀ (index : Nat) (i : OutputInputs), plan.outputs[index]? = some i →
    ∃ proof, source.component.outputProofs[index]? = some proof ∧ i.Admitted g ∧ ∃ w, OutputMeaning g p i w
  binding : RedJubjub.BindingValid g red plan.bindingKey plan.message (source.bindingSig.extract raw)

end Zcash.Validation.Historical.SaplingAuthorization
