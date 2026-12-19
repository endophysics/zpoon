module

public import Zcash.Experimental.NU8.Block.Spec
public import Zcash.Experimental.NU8.Block.WireExec
public import Zcash.Commitments.HistoryAuthorization.Exec
public import Zcash.Validation.Historical.MixedBlockCommitmentsStaged
public import Zcash.Transaction.Digest.V7.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Block

open Zcash.Encoding.Fields (Cursor)
open Zcash.Commitments Zcash.Primitives
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockProjection (PlannedTransaction)
open Zcash.Validation.Historical.V6ComputedProjection (hash32)
open Zcash.Types (Hash32)

structure Input where
  cursor : Cursor
  job : Nat
  countBudget : Nat
  budget : Nat

inductive Error where
  | wire (error : Wire.Error)
  | rawLimit | empty | paddedLimit
  | oldAdmission (index : Nat) (error : MixedBlockProjection.Error)
  | messageLimit (index : Nat)
  | v7 (index : Nat) (error : Zcash.Transaction.Digest.V7.SourceError)
  | sha (error : Sha256.Batch.Error)
  | oldProvider (index : Nat) (error : Zcash.Transaction.Digest.V5.Staged.Error)
  | v7Provider (index : Nat) (error : Zcash.Transaction.Digest.V7.Staged.Error)
  | tree (error : TransactionMerkle.BatchError)
  | authorization (error : AuthorizationMerkle.Error)
  | combined (error : Blake2b256.Batch.Error)

inductive Item where
  | old (plan : PlannedTransaction)
  | v7 (original : Zcash.Transaction.V7.Envelope.View) (joined : Zcash.Transaction.Digest.V7.Joined)
      (roots : Zcash.Transaction.Digest.V7.Plan)

structure Plan where
  view : Wire.View
  items : List Item

open Zcash.Transaction in
def oldFits : PlannedTransaction → Bool
  | .preV5 v _ _ => decide (v.span.length ≤ Sha256.Batch.maxInputBytes)
  | .v5 v _ => MixedBlockCommitments.Staged.v5Fits (Identity.V5.tree v) &&
      MixedBlockCommitments.Staged.v5Fits (AuthorizationCommitment.V5.tree v)
  | .v6 v _ => MixedBlockCommitments.Staged.v5Fits (Identity.V6.tree v) &&
      MixedBlockCommitments.Staged.v5Fits (AuthorizationCommitment.V6.tree v)

open Zcash.Transaction.Digest in
def prepare (budget : Nat) : Wire.Tx × Nat → Except Error Item
  | (.old v, i) => do
    let plan ← (MixedBlockProjection.planTransaction i v).mapError (.oldAdmission i)
    if oldFits plan then return .old plan else .error (.messageLimit i)
  | (.v7 v, i) => do
    let joined ← (V7.decode budget (Wire.Tx.v7 v).source).mapError (.v7 i)
    let roots := V7.Build.plan (V7.fields joined) none
    if V7.Fits roots budget then return .v7 v joined roots else .error (.v7 i .budget)

/-- No provider is in scope until every original occurrence, including the
last, has passed the same admission and message guards as the pure route. -/
def preflight (q : Input) : Except Error Plan := do
  if q.cursor.remaining > MixedBlockCommitments.Staged.maxRawBytes then throw .rawLimit
  let view ← (Wire.decodeExactWithBudget q.countBudget q.cursor).mapError Error.wire
  if view.transactions.isEmpty then throw .empty
  if view.transactions.length.nextPowerOfTwo > MixedBlockCommitments.maxPaddedLeaves then throw .paddedLimit
  let items ← view.transactions.zipIdx.mapM (prepare q.budget)
  return ⟨view, items⟩

open Zcash.Transaction in
def row5 (i : Nat) (v : V5.View) (admission : V5Projection.DTOAdmission (V5Projection.fields v))
    (id auth : Blake2b256.Digest) : Row :=
  let t := V5ComputedProjection.assemble (V5Projection.Scope.ofView i v) (V5Projection.fields v)
    admission ⟨id⟩ ⟨auth⟩ ⟨rfl, rfl, rfl⟩
  ⟨i, (Wire.Tx.old (.v5 v)).source, .old t, hash32 auth⟩

open Zcash.Transaction in
def row6 (i : Nat) (v : V6.View) (admission : V6Projection.DTOAdmission (V6Projection.fields v))
    (id auth : Blake2b256.Digest) : Row :=
  let t := V6Projection.assembleDigests (V6Projection.fields v) admission (hash32 id) (hash32 auth)
  ⟨i, (Wire.Tx.old (.v6 v)).source, .old t, hash32 auth⟩

open Zcash.Transaction in
def project (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (job : Nat) :
    Item × Nat → Row
  | (.old (.preV5 v domain bounded), i) =>
    let t := SupportedProjection.fields (Identity.PreV5.identify sha)
      (SupportedBlockProjection.restrictedCursor v) v domain bounded
    ⟨i, (Wire.Tx.old v).source, .old t, AuthorizationMerkle.preV5Leaf⟩
  | (.old (.v5 v admission), i) => row5 i v admission
      (Identity.V5.digest hash v).raw (AuthorizationCommitment.V5.digest hash v).raw
  | (.old (.v6 v admission), i) => row6 i v admission
      (Identity.V6.digest hash v).raw (AuthorizationCommitment.V6.digest hash v).raw
  | (.v7 original v roots, i) =>
    let result := Digest.V7.purePlan hash ⟨job, i⟩ roots
    ⟨i, (Wire.Tx.v7 original).source, .v7 v result, hash32 result.auth⟩

/-- The two trees consume the very same list. No zip, optional digest,
header claim or caller-supplied leaf list participates. -/
def construct (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (job : Nat)
    (plan : Plan) : Except Error Result := do
  let rows := plan.items.zipIdx.map (project sha hash job)
  let auth ← (AuthorizationMerkle.reduce hash (rows.map Row.authorization)
    MixedBlockCommitments.maxPaddedLeaves).mapError Error.authorization
  return ⟨plan.view, MixedBlockProjection.fingerprintValue (sha (BlockProjection.originalBlockBytes plan.view)),
    MixedBlockProjection.headerIdentity sha (BlockProjection.originalHeaderBytes plan.view.header), rows,
    TransactionMerkle.reduce sha (rows.map Row.txid), auth⟩

def decodeExact (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (q : Input) :
    Except Error Result := preflight q >>= construct sha hash q.job

def compareHeader (ctx : Context) (r : Result) (combined : Hash32) : Except HeaderError Checked :=
  if ctx.mode = .historyAuthorization then
    if r.view.header.parentHash.toWireBytes = ctx.cut.parentId then
      if ctx.epoch ≠ 0 ∧ r.view.transactions.all (matchesEpoch ctx.epoch) then
        if r.view.header.merkleRoot = r.transactionTree.root then
          if r.view.header.commitment = combined then .ok ⟨combined⟩ else .error .commitment
        else .error .merkle
      else .error .branch
    else .error .parent
  else .error .unsupportedMode

def check (hash : Blake2b256.Interpretation) (ctx : Context) (r : Result) : Except HeaderError Checked :=
  if ctx.mode = .historyAuthorization then
    compareHeader ctx r (HistoryAuthorization.combine hash ctx.history r.authorizationRoot)
  else .error .unsupportedMode

end Zcash.Experimental.NU8.Block
