module

public import Zcash.Validation.Historical.SaplingV4Spec
public import Zcash.Validation.Historical.SaplingAuthorizationExec
public import Zcash.Transaction.SignatureDigest.ScriptZipExec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingV4

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256 Zcash.Upgrades.Historical
open SaplingAuthorization (Error Fields Plan assemble readPoint spendKey outputKey)
open Zcash.Transaction.SignatureDigest hiding Plan

def candidate (projection : MixedBlockProjection.Projection) (job : Job) : Option Zcash.Transaction.V4.View :=
  if job.kind = .sapling then
    match projection.view.transactions[job.txIndex]? with
    | some (.v4 tx) => some tx
    | _ => none
  else none

/-- Perform all source/context tests before building any digest messages or
asking for a provider exchange. The prepared job owns the occurrence context;
there are no uncommitted previous outputs to fill in for ZIP 243. -/
def preflight (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (job : Job) (tx : Zcash.Transaction.V4.View) : Option Occurrence :=
  match eraAt prepared.before.profile.consensus (prepared.before.height + 1), tx.bindingSig with
  | some era, some signature =>
    if job = semanticBaseJob prepared.before prepared.block .sapling job.txIndex 0
        [] ByteArray.empty ByteArray.empty [] none ∧
        prepared.block.hash = projection.block.hash ∧ prepared.block.rawSha256 = projection.block.rawSha256 ∧
        era = prepared.era ∧ Zcash.Transaction.V4.SelectsV4 tx.version tx.groupId ∧
        prepared.effective.format.acceptsVersion tx.version.raw tx.version.overwintered tx.groupId.toNat 0 ∧
        0 < tx.spends.length + tx.saplingOutputs.length then
      some ⟨job, tx, era, signaturePolicyAt prepared, signature⟩
    else none
  | _, _ => none

def select (prepared : Prepared) (projection : MixedBlockProjection.Projection) (job : Job) : Option Occurrence := do
  let tx ← candidate projection job
  preflight prepared projection job tx

def spend (g : GroupOps) (s : WireV4.Spend.View) (row : List Nat) :
    Except Error {i : SpendInputs // SpendSource g s i} := do
  let (ru :: rv :: cu :: cv :: _) := row | throw .shape
  match decoded : decodeBase s.anchor with
  | none => throw .field
  | some a =>
    let key ← readPoint g s.rk ru rv
    let value ← readPoint g s.cv cu cv
    return ⟨⟨a, value.val, s.nullifier, key.val⟩, decoded, value.property, rfl, key.property⟩

def output (g : GroupOps) (o : WireV4.Output.View) (row : List Nat) :
    Except Error {i : OutputInputs // OutputSource g o i} := do
  let (cu :: cv :: eu :: ev :: _) := row | throw .shape
  match decoded : decodeBase o.cmu with
  | none => throw .field
  | some cmu =>
    let value ← readPoint g o.cv cu cv
    let ephemeral ← readPoint g o.ephemeralKey eu ev
    return ⟨⟨value.val, cmu, ephemeral.val⟩, value.property, decoded, ephemeral.property⟩

/-- Observations propose only coordinates. We check the range, curve,
compression and non-small-order conditions and reconstruct every field. -/
def buildFields (g : GroupOps) (source : Occurrence) (spends outputs : List (List Nat)) :
    Except Error {fields : Fields // SourceFields g source fields} := do
  let ss ← assemble (spend g) source.transaction.spends spends
  let os ← assemble (output g) source.transaction.saplingOutputs outputs
  let key := g.bindingKey (ss.val.map (·.cv)) (os.val.map (·.cv)) source.balance
  return ⟨⟨ss.val, os.val, key⟩, ss.property, os.property, rfl⟩

def message (hash : Interpretation) (source : Occurrence) : Except Error Digest :=
  (Zcash.Transaction.SignatureDigest.V4.digest hash source.transaction source.context).mapError fun _ => .message

def buildPlan (g : GroupOps) (hash : Interpretation) (source : Occurrence) (spends outputs : List (List Nat)) :
    Except Error Plan := do
  let fields ← buildFields g source spends outputs
  let digest ← message hash source
  return ⟨fields.val, digest⟩

def spendCall (raw : ByteArray) (i : SpendInputs) (row : WireV4.Spend.View) : SaplingV4SpendCall :=
  ⟨i.cv.representation, i.rk.representation, i.nullifier, row.anchor, row.proofSpan.extract raw,
   row.spendAuthSigSpan.extract raw, i.instanceValues.map Fin.val⟩

def outputCall (raw : ByteArray) (i : OutputInputs) (row : WireV4.Output.View) : SaplingOutputCall :=
  SaplingAuthorization.outputCall raw i row.proofSpan

/-- Both Native batch markers are required; they do not represent individual
proof verdicts. Setup identifiers are selected independently of the provider. -/
def batch (plan : Plan) (source : Occurrence) : SaplingV4Batch :=
  let tx := source.transaction
  ⟨4, source.branchId, source.balance, plan.message.val, plan.bindingKey.representation,
    source.bindingSignature, plan.spends.zipWith (spendCall tx.bytes) tx.spends,
    plan.outputs.zipWith (outputCall tx.bytes) tx.saplingOutputs, spendKey, outputKey, true, true⟩

def compareBatch (source : Occurrence) (fields : Fields) (digest : Digest) (observed : SaplingV4Batch) :
    Except Error Unit :=
  if batch ⟨fields, digest⟩ source = observed then .ok () else .error .discrepancy

/-- Distinguish an inapplicable job from an applicable job with failed
selection or an absent observation. Neither absence nor surplus can stand
in for a V4 authorization on the successful mixed route. -/
def selectObservation (prepared : Prepared) (projection : MixedBlockProjection.Projection) (r : Receipt) :
    Except Error (Option (Occurrence × SaplingV4Batch)) :=
  match candidate projection r.job, r.saplingV4Authorization with
  | none, none => .ok none
  | some tx, some observed =>
    match preflight prepared projection r.job tx with
    | none => .error .association
    | some source =>
      if r.ok = true ∧ r.code = .ok then
        if observed.format = 4 ∧ observed.branchId = source.branchId then .ok (some (source, observed))
        else .error .discrepancy
      else .error .association
  | _, _ => .error .association

def checkOne (hash : Interpretation) (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (r : Receipt) : Except Error Unit := do
  let some (source, observed) ← selectObservation prepared projection r | return ()
  let plan ← buildPlan Coordinates.group hash source (observed.spends.map (·.inputs)) (observed.outputs.map (·.inputs))
  compareBatch source plan.toFields plan.message observed

def check (hash : Interpretation) (prepared : Prepared) (projection : MixedBlockProjection.Projection) :
    List Receipt → Except Error Unit
  | [] => .ok ()
  | r :: rs => checkOne hash prepared projection r >>= fun _ => check hash prepared projection rs

/-- Use the reserved bundle-wide Sapling role, distinct from interactive
Script trials. The request identity includes version 4, invocation and
transaction ordinal. The parent-selected branch fixes final personalization;
the component hashes themselves do not depend on branch. -/
def signingRequest : Nat := 3

def stageError : ScriptZip.Error → Error
  | .contextV3 | .contextV4 => .message
  | .batch e => .schedule (.batch e)
  | .finalCardinality => .schedule .schedule

def messageM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply)) (job : Nat)
    (source : Occurrence) : m (Except Error Digest) := do
  return (← ScriptZip.digestM exchange job source.job.txIndex signingRequest (.v4 source.transaction)
    source.context).mapError stageError

/-- Construct the same plan from source and represented point coordinates,
using checked primitive replies. No native acceptance is used. -/
def buildPlanM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply)) (job : Nat)
    (g : GroupOps) (source : Occurrence) (spends outputs : List (List Nat)) : m (Except Error Plan) :=
  match buildFields g source spends outputs with
  | .error e => pure (.error e)
  | .ok fields => do
    return (← messageM exchange job source).map (fun digest => ⟨fields.val, digest⟩)

def checkOneM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply)) (job : Nat)
    (prepared : Prepared) (projection : MixedBlockProjection.Projection) (r : Receipt) : m (Except Error Unit) :=
  match selectObservation prepared projection r with
  | .error e => pure (.error e)
  | .ok none => pure (.ok ())
  | .ok (some (source, observed)) => do
    match ← buildPlanM exchange job Coordinates.group source (observed.spends.map (·.inputs))
        (observed.outputs.map (·.inputs)) with
    | .error e => return .error e
    | .ok plan => return compareBatch source plan.toFields plan.message observed

def checkM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply)) (job : Nat)
    (prepared : Prepared) (projection : MixedBlockProjection.Projection) : List Receipt → m (Except Error Unit)
  | [] => pure (.ok ())
  | r :: rs => do
    match ← checkOneM exchange job prepared projection r with
    | .error e => pure (.error e)
    | .ok _ => checkM exchange job prepared projection rs

/-- Local BLAKE2b instantiation: no staged provider or previous-output context. -/
def checkLocal := check Zcash.Primitives.Blake2b256.hash

end Zcash.Validation.Historical.SaplingV4
