module

public import Zcash.Validation.Historical.SaplingPlanSpec
public import Zcash.Pools.Sapling.Statement.Coordinates
public import Zcash.Transaction.Digest.V5.Staged
public import Zcash.Transaction.SignatureDigest.V5.Exec
public import Zcash.Transaction.SignatureDigest.V6.Exec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Types Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256 (Interpretation Digest)
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Transaction.Digest.V5 (Node)
open Zcash.Transaction.Digest.V5.Staged (Scope runSelectedM)

/-- A mismatch against a purportedly successful native call is a provider
failure. It is not a new negative consensus verdict. -/
inductive PointRole where
  | spendCv | spendKey | outputCv | ephemeralKey
  deriving DecidableEq, Repr

inductive PointIssue where
  | invalidEncoding | smallOrder
  deriving DecidableEq, Repr

inductive Error where
  | shape | field | point | smallOrder | association | message | discrepancy
  | pointAt (role : PointRole) (ordinal : Nat) (issue : PointIssue)
  | schedule (error : Zcash.Transaction.Digest.V5.Staged.Error)
  deriving DecidableEq, Repr

def readPoint (g : GroupOps) (raw : Hash32) (u v : Nat) :
    Except Error {p : Point // Represented g raw p} :=
  if hu : u < jubjubQ then
    if hv : v < jubjubQ then
      let p : Point := ⟨⟨u, hu⟩, ⟨v, hv⟩, raw⟩
      letI : Decidable p.WellFormed := by unfold Point.WellFormed Point.OnCurve Point.Canonical; infer_instance
      if valid : p.WellFormed then
        if admitted : g.nonSmall p = true then .ok ⟨p, rfl, valid, admitted⟩ else .error .smallOrder
      else .error .point
    else .error .field
  else .error .field

def spend (g : GroupOps) (anchor : Option Hash32) (s : WireV5.Spend.View) (row : List Nat) :
    Except Error {i : SpendInputs // SpendSource g anchor s i} := do
  let (ru :: rv :: cu :: cv :: _) := row | throw .shape
  match shared : anchor.bind decodeBase with
  | none => throw .field
  | some a =>
    let key ← readPoint g s.rk ru rv
    let value ← readPoint g s.cv cu cv
    return ⟨⟨a, value.val, s.nullifier, key.val⟩, shared, value.property, rfl, key.property⟩

def output (g : GroupOps) (o : WireV5.Output.View) (row : List Nat) :
    Except Error {i : OutputInputs // OutputSource g o i} := do
  let (cu :: cv :: eu :: ev :: _) := row | throw .shape
  match decoded : decodeBase o.cmu with
  | none => throw .field
  | some cmu =>
    let value ← readPoint g o.cv cu cv
    let ephemeral ← readPoint g o.ephemeralKey eu ev
    return ⟨⟨value.val, cmu, ephemeral.val⟩, value.property, decoded, ephemeral.property⟩

def assemble {R : α → β → Prop}
    (read : (x : α) → List Nat → Except Error {y : β // R x y}) :
    (xs : List α) → List (List Nat) → Except Error {ys : List β // Rows R xs ys}
  | [], [] => .ok ⟨[], .nil⟩
  | x :: xs, h :: hs => do
    let head ← read x h
    let tail ← assemble read xs hs
    return ⟨head.val :: tail.val, .cons head.property tail.property⟩
  | _, _ => .error .shape

/-- Hints supply only affine coordinates, checked by the equation and the
canonical compression of each original word. No native key or message is
used to construct the plan. -/
def buildFields (g : GroupOps) (source : Occurrence) (spends outputs : List (List Nat)) :
    Except Error {fields : Fields // SourceFields g source fields} := do
  let ss ← assemble (spend g (source.component.anchor.map Prod.fst)) source.component.spends spends
  let os ← assemble (output g) source.component.outputs outputs
  let key := g.bindingKey (ss.val.map (·.cv)) (os.val.map (·.cv)) source.balance
  return ⟨⟨ss.val, os.val, key⟩, ss.property, os.property, rfl⟩

def signingTree (source : Occurrence) : Except Error Node :=
  match source.transaction with
  | .v5 tx => (Zcash.Transaction.SignatureDigest.V5.tree tx
      (V5SignatureDigest.shieldedContext source.job.previousOutputs)).mapError fun _ => .message
  | .v6 tx => (Zcash.Transaction.SignatureDigest.V6.tree tx
      (V6SignatureDigest.shieldedContext source.job.previousOutputs)).mapError fun _ => .message

def buildPlan (g : GroupOps) (hash : Interpretation) (source : Occurrence) (spends outputs : List (List Nat)) :
    Except Error Plan := do
  let fields ← buildFields g source spends outputs
  let tree ← signingTree source
  return ⟨fields.val, tree.eval hash⟩

def spendCall (raw : ByteArray) (i : SpendInputs) (spans : Zcash.Encoding.Fields.Span × Zcash.Encoding.Fields.Span) :
    SaplingSpendCall :=
  ⟨i.cv.representation, i.rk.representation, i.nullifier, spans.1.extract raw, spans.2.extract raw,
   i.instanceValues.map Fin.val⟩

def outputCall (raw : ByteArray) (i : OutputInputs) (proof : Zcash.Encoding.Fields.Span) : SaplingOutputCall :=
  ⟨i.cv.representation, encodeBase i.cmu, i.ephemeralKey.representation, proof.extract raw,
   i.instanceValues.map Fin.val⟩

/-- Exactly the API-facing rows. Lengths of all parallel source arrays are
proved from AuthorizationWireSpec, independently of native receipt counts. -/
def Plan.batch (plan : Plan) (source : Occurrence) : SaplingBatch :=
  let view := source.component
  let raw := source.transaction.bytes
  ⟨format source.transaction, source.balance, view.anchor.map Prod.fst, plan.message.val,
    plan.bindingKey.representation, source.bindingSignature,
    plan.spends.zipWith (spendCall raw) (view.spendProofs.zip view.spendAuthSigs),
    plan.outputs.zipWith (outputCall raw) view.outputProofs, spendKey, outputKey, true, true⟩

def modern : Zcash.Transaction.Supported.View → Option ActionAuthorization.TxView
  | .v5 v => some (.v5 v)
  | .v6 v => some (.v6 v)
  | _ => none

def select (projection : MixedBlockProjection.Projection) (job : Job) : Option Occurrence := do
  guard (job.kind = .sapling)
  let view ← projection.view.transactions[job.txIndex]?.bind modern
  let (balance, span) ← (componentOf view).balance
  let signature ← (componentOf view).bindingSig
  return ⟨job, view, balance, span, signature⟩

/-- Scope 3 is the common Sapling binding request, shared with every Spend. -/
def signingScope (job : Nat) (source : Occurrence) : Scope :=
  ⟨job, source.job.txIndex, 0, some 3, match source.transaction with | .v5 _ => none | .v6 _ => some 6⟩

def compareBatch (source : Occurrence) (fields : Fields) (message : Digest) (batch : SaplingBatch) : Except Error Unit :=
  if (Plan.mk fields message).batch source = batch then .ok () else .error .discrepancy

/-- Check only the successful, completely associated receipt stream. V4
has no V5/V6 observation, and neither does a non-Sapling operation. -/
def checkOne (hash : Interpretation) (projection : MixedBlockProjection.Projection) (r : Receipt) : Except Error Unit :=
  match select projection r.job, r.saplingAuthorization with
  | none, none => .ok ()
  | some source, some batch => do
    let p ← buildPlan Coordinates.group hash source (batch.spends.map (·.inputs)) (batch.outputs.map (·.inputs))
    compareBatch source p.toFields p.message batch
  | _, _ => .error .association

def check (hash : Interpretation) (projection : MixedBlockProjection.Projection) : List Receipt → Except Error Unit
  | [] => .ok ()
  | r :: rs => checkOne hash projection r >>= fun _ => check hash projection rs

def checkOneM [Monad m] (exchange : List Request → m (List Reply)) (job : Nat)
    (projection : MixedBlockProjection.Projection) (r : Receipt) : m (Except Error Unit) :=
  match select projection r.job, r.saplingAuthorization with
  | none, none => pure (.ok ())
  | some source, some batch =>
    match buildFields Coordinates.group source (batch.spends.map (·.inputs)) (batch.outputs.map (·.inputs)) with
    | .error e => pure (.error e)
    | .ok fields =>
      match signingTree source with
      | .error e => pure (.error e)
      | .ok tree => do
        match ← runSelectedM exchange (signingScope job source) tree with
        | .error e => pure (.error (.schedule e))
        | .ok message => pure (compareBatch source fields.val message batch)
  | _, _ => pure (.error .association)

def checkM [Monad m] (exchange : List Request → m (List Reply)) (job : Nat)
    (projection : MixedBlockProjection.Projection) : List Receipt → m (Except Error Unit)
  | [] => pure (.ok ())
  | r :: rs => do
    match ← checkOneM exchange job projection r with
    | .error e => pure (.error e)
    | .ok _ => checkM exchange job projection rs

end Zcash.Validation.Historical.SaplingAuthorization
