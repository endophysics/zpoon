module

public import Zcash.Validation.Historical.SaplingGroth16.Route
public import Zcash.Validation.Historical.SaplingGroth16.SignatureV4
import all Zcash.Validation.Historical.RedJubjub.Route

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives
open SaplingAuthorization (Plan Rows)

private def readSpend (row : WireV4.Spend.View) :
    Except SaplingAuthorization.Error {i : SpendInputs // SaplingV4.SpendSource RedJubjub.group row i} := do
  let cv ← RedJubjub.point row.cv
  let rk ← RedJubjub.point row.rk
  match anchor : decodeBase row.anchor with
  | none => throw .field
  | some a => return ⟨⟨a, cv.val, row.nullifier, rk.val⟩, anchor, cv.property, rfl, rk.property⟩

private def readOutput (row : WireV4.Output.View) :
    Except SaplingAuthorization.Error {i : OutputInputs // SaplingV4.OutputSource RedJubjub.group row i} := do
  let cv ← RedJubjub.point row.cv
  let epk ← RedJubjub.point row.ephemeralKey
  match cmu : decodeBase row.cmu with
  | none => throw .field
  | some c => return ⟨⟨cv.val, c, epk.val⟩, cv.property, cmu, epk.property⟩

/-- Read the original V4 fields. Each Spend supplies its own anchor, while
the binding key is computed from all original commitments and the balance. -/
@[no_expose]
def buildV4Fields (source : SaplingV4.Occurrence) :
    Except SaplingAuthorization.Error {fields : SaplingAuthorization.Fields //
      SaplingV4.SourceFields RedJubjub.group source fields} := do
  let spends ← RedJubjub.collect readSpend source.transaction.spends
  let outputs ← RedJubjub.collect readOutput source.transaction.saplingOutputs
  let key := RedJubjub.group.bindingKey (spends.val.map (·.cv)) (outputs.val.map (·.cv)) source.balance
  return ⟨⟨spends.val, outputs.val, key⟩, spends.property, outputs.property, rfl⟩

def V4SpendSignature (source : SaplingV4.Occurrence) (message : Blake2b256.Digest)
    (row : WireV4.Spend.View) (i : SpendInputs) : Prop :=
  SaplingV4.SpendValid source.policy RedJubjub.group RedJubjub.crypto i.rk message
    (row.spendAuthSigSpan.extract source.transaction.bytes)

private def checkSpendSignatures (source : SaplingV4.Occurrence) (message : Blake2b256.Digest) (ordinal : Nat) :
    (rows : List WireV4.Spend.View) → (inputs : List SpendInputs) →
    Except RedJubjub.Error (PLift (Rows (V4SpendSignature source message) rows inputs))
  | [], [] => .ok ⟨.nil⟩
  | row :: rows, i :: inputs => do
    let signature := row.spendAuthSigSpan.extract source.transaction.bytes
    if h : SaplingV4.verifyPoint source.policy RedJubjub.group.spendBase i.rk message signature = true then
      let rest ← checkSpendSignatures source message (ordinal + 1) rows inputs
      return ⟨.cons ((SaplingV4.verifyPoint_iff _ _ _ _ _).mp h) rest.down⟩
    else throw (.invalid source.job (some ordinal))
  | _, _ => .error .association

/-- One successful decision for every original Spend signature and proof,
every original Output proof, and the original binding signature. The V4
occurrence owns the deployment-selected policy and ZIP 243 branch. -/
structure V4Inventory (keys : Keys) (source : SaplingV4.Occurrence) where
  plan : Plan
  fields : SaplingV4.SourceFields RedJubjub.group source plan.toFields
  message : SaplingV4.message Blake2b256.hash source = .ok plan.message
  spendSignatures : Rows (V4SpendSignature source plan.message) source.transaction.spends plan.spends
  binding : SaplingV4.BindingValid source.policy RedJubjub.group RedJubjub.crypto plan.bindingKey
    plan.message source.bindingSignature
  spendProofs : ProofRows keys.Computed source.transaction.bytes .spend plan.spends
    (source.transaction.spends.map (·.proofSpan))
  outputProofs : ProofRows keys.Computed source.transaction.bytes .output plan.outputs
    (source.transaction.saplingOutputs.map (·.proofSpan))

/-- Apply the independent ZIP 243 source specification using the original
wire grammar already established by preparation. -/
theorem V4Inventory.sourcePlan {keys : Keys} {source : SaplingV4.Occurrence} (checked : V4Inventory keys source)
    (wire : Zcash.Transaction.V4.ViewWireSpec source.transaction.cursor source.transaction source.transaction.next) :
    SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash source checked.plan :=
  ⟨checked.fields, (SaplingV4.message_iff wire).mp checked.message⟩

/-- Verify a selected original V4 occurrence, independent of all provider
receipts. In particular, output-only bundles still require Binding. -/
@[no_expose]
def checkOriginalV4 (keys : Keys) (source : SaplingV4.Occurrence) :
    Except (InventoryError Groth16.CheckError) (V4Inventory keys source) := do
  let fields ← (buildV4Fields source).mapError fun e => .signature (.fields source.job e)
  match computed : SaplingV4.message Blake2b256.hash source with
  | .error e => throw (.signature (.fields source.job e))
  | .ok digest =>
    let plan : Plan := ⟨fields.val, digest⟩
    let signatures ← (checkSpendSignatures source digest 0 source.transaction.spends plan.spends).mapError .signature
    if h : SaplingV4.verifyPoint source.policy RedJubjub.group.randomnessBase plan.bindingKey digest
        source.bindingSignature = true then
      let spends ← checkRows keys.verify source.transaction.bytes .spend 0 plan.spends
        (source.transaction.spends.map (·.proofSpan))
      let outputs ← checkRows keys.verify source.transaction.bytes .output 0 plan.outputs
        (source.transaction.saplingOutputs.map (·.proofSpan))
      return ⟨plan, fields.property, computed, signatures.down, (SaplingV4.verifyPoint_iff _ _ _ _ _).mp h,
        spends.down, outputs.down⟩
    else throw (.signature (.invalid source.job none))

end Zcash.Validation.Historical.SaplingGroth16
