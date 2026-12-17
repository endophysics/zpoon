module

public import Zcash.Commitments.AuthorizationMerkle.Batches
public import Zcash.Commitments.TransactionMerkle.Batches
public import Zcash.Transaction.AuthorizationCommitment.V6.Exec
public import Zcash.Transaction.Digest.V5.Staged
public import Zcash.Transaction.Digest.V6.Staged
public import Zcash.Transaction.Identity.V6.Exec
public import Zcash.Validation.Historical.MixedBlockCommitmentsExec
public import Zcash.Validation.Historical.MixedBlockCommitmentsStagedSpec
public import Zcash.Validation.Historical.V6ComputedProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockCommitments.Staged

open Zcash.Encoding.Fields (Cursor)
open Zcash.Types (Hash32)

inductive Error where
  | projection (error : MixedBlockProjection.Error)
  | commitment (error : MixedBlockCommitments.Error)
  | rawLimit
  | v5Resource (index : Nat)
  | v6Resource (index : Nat)
  | sha (error : Zcash.Primitives.Sha256.Batch.Error)
  | v5 (error : Zcash.Transaction.Digest.V5.Staged.Error)
  | v6 (error : Zcash.Transaction.Digest.V5.Staged.Error)
  | transactionMerkle (error : Zcash.Commitments.TransactionMerkle.BatchError)
  | authorization (error : Zcash.Commitments.AuthorizationMerkle.Error)
  | schedule
  deriving DecidableEq, Repr

mutual
def workFits (limit : Nat) (work : Zcash.Transaction.Digest.V5.Staged.Work) : Bool :=
  match work with
  | .done .. => true
  | .hash _ _ leading children suffix =>
      decide (leading.size + 32 * children.length + suffix.size ≤
        min limit Zcash.Primitives.Blake2b256.Batch.maxInputBytes) &&
        worksFit limit children
termination_by structural work

def worksFit (limit : Nat) (works : List Zcash.Transaction.Digest.V5.Staged.Work) : Bool :=
  match works with
  | [] => true
  | work :: works => workFits limit work && worksFit limit works
termination_by structural works
end

def v5Fits (node : Zcash.Transaction.Digest.V5.Node) : Bool :=
  workFits Zcash.Primitives.Blake2b256.Batch.maxInputBytes
    (Zcash.Transaction.Digest.V5.Staged.compile node)

def checkV5Resources (index : Nat) (view : Zcash.Transaction.V5.View) :
    Except Error Unit :=
  if v5Fits (Zcash.Transaction.Identity.V5.tree view) then
    if v5Fits (Zcash.Transaction.AuthorizationCommitment.V5.tree view) then
      .ok ()
    else .error (.v5Resource index)
  else .error (.v5Resource index)

def checkV6Resources (index : Nat) (view : Zcash.Transaction.V6.View) :
    Except Error Unit :=
  if v5Fits (Zcash.Transaction.Identity.V6.tree view) then
    if v5Fits (Zcash.Transaction.AuthorizationCommitment.V6.tree view) then
      .ok ()
    else .error (.v6Resource index)
  else .error (.v6Resource index)

def checkPlanResources : Nat → List MixedBlockProjection.PlannedTransaction →
    Except Error Unit
  | _, [] => .ok ()
  | index, .preV5 _ _ _ :: transactions =>
      checkPlanResources (index + 1) transactions
  | index, .v5 view _ :: transactions => do
      checkV5Resources index view
      checkPlanResources (index + 1) transactions
  | index, .v6 view _ :: transactions => do
      checkV6Resources index view
      checkPlanResources (index + 1) transactions

def checkResources (plan : MixedBlockProjection.Plan) : Except Error Unit := do
  if (rawBytes plan).size ≤ maxRawBytes then pure () else throw .rawLimit
  if (headerBytes plan).size ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes then pure ()
    else throw .rawLimit
  if (legacyInputs 0 plan.transactions).all
      (fun input => decide (input.2.size ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes)) then
    pure ()
  else throw .rawLimit
  checkPlanResources 0 plan.transactions

/-- Complete framing, DTO admission, count, raw-size, and V5/V6 work checks all
finish before this entrypoint exposes either primitive exchange. -/
def preflight (cursor : Cursor) : Except Error MixedBlockProjection.Plan := do
  let plan ← MixedBlockProjection.planExact cursor |>.mapError .projection
  MixedBlockCommitments.checkCount plan.view.transactions.length |>.mapError .commitment
  checkResources plan
  pure plan


def projectTransactionsM [Monad m]
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      m (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job : Nat) : Nat → List MixedBlockProjection.PlannedTransaction → List Hash32 →
      m (Except Error (List Zcash.Validation.Historical.Transaction))
  | _, [], [] => pure (.ok [])
  | _, [], _ => pure (.error .schedule)
  | index, .preV5 view domain bounded :: transactions, identity :: identities => do
      match ← projectTransactionsM blakeExchange job (index + 1) transactions identities with
      | .error error => pure (.error error)
      | .ok projected =>
          pure (.ok (Zcash.Validation.Historical.SupportedProjection.fields (fun _ => identity)
            (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)
            view domain bounded :: projected))
  | _, .preV5 _ _ _ :: _, [] => pure (.error .schedule)
  | index, .v5 view admission :: transactions, identities => do
      let scope : Zcash.Transaction.Digest.V5.Staged.Scope :=
        { job, occurrence := index, index := 0, signingRequest := none }
      match ← Zcash.Transaction.Digest.V5.Staged.runM blakeExchange scope
          (Zcash.Transaction.Identity.V5.tree view) with
      | .error error => pure (.error (.v5 error))
      | .ok transactionId =>
        match ← Zcash.Transaction.Digest.V5.Staged.runM blakeExchange scope
            (Zcash.Transaction.AuthorizationCommitment.V5.tree view) with
        | .error error => pure (.error (.v5 error))
        | .ok authorization =>
          match ← projectTransactionsM blakeExchange job (index + 1) transactions identities with
          | .error error => pure (.error error)
          | .ok projected =>
            pure (.ok (Zcash.Validation.Historical.V5ComputedProjection.assemble
              (Zcash.Validation.Historical.V5Projection.Scope.ofView index view)
              (Zcash.Validation.Historical.V5Projection.fields view) admission
              ⟨transactionId⟩ ⟨authorization⟩ ⟨rfl, rfl, rfl⟩ :: projected))
  | index, .v6 view admission :: transactions, identities => do
      let scope := Zcash.Transaction.Digest.V6.Staged.scope job index 0 none
      match ← Zcash.Transaction.Digest.V5.Staged.runM blakeExchange scope
          (Zcash.Transaction.Identity.V6.tree view) with
      | .error error => pure (.error (.v6 error))
      | .ok transactionId =>
        match ← Zcash.Transaction.Digest.V5.Staged.runM blakeExchange scope
            (Zcash.Transaction.AuthorizationCommitment.V6.tree view) with
        | .error error => pure (.error (.v6 error))
        | .ok authorization =>
          match ← projectTransactionsM blakeExchange job (index + 1) transactions identities with
          | .error error => pure (.error error)
          | .ok projected =>
            pure (.ok (Zcash.Validation.Historical.V6Projection.assembleDigests
              (Zcash.Validation.Historical.V6Projection.fields view) admission
              (Zcash.Validation.Historical.V6ComputedProjection.hash32 transactionId)
              (Zcash.Validation.Historical.V6ComputedProjection.hash32 authorization) :: projected))

def fingerprintM [Monad m]
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request →
      m (List Zcash.Primitives.Sha256.Batch.Reply))
    (job : Nat) (plan : MixedBlockProjection.Plan) : m (Except Error Hash32) := do
  match ← Zcash.Primitives.Sha256.Batch.runSingleDigestM shaExchange job .blockFingerprint 0
      (rawBytes plan) with
  | .error error => pure (.error (.sha error))
  | .ok digest => pure (.ok (MixedBlockProjection.fingerprintValue digest))

def headerM [Monad m]
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request →
      m (List Zcash.Primitives.Sha256.Batch.Reply))
    (job : Nat) (plan : MixedBlockProjection.Plan) : m (Except Error Hash32) := do
  match ← Zcash.Primitives.Sha256.Batch.runDoubleAtM shaExchange job .blockHeader 0
      (Zcash.Validation.Historical.BlockProjection.originalHeaderBytes plan.view.header) with
  | .error error => pure (.error (.sha error))
  | .ok header => pure (.ok header)

/-- Run the actual primitive staging after a complete plan has already passed
all structural and operational guards. Responses are consumed only after their
complete request echo and output width are checked. -/
def decodeExactM [Monad m]
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request →
      m (List Zcash.Primitives.Sha256.Batch.Reply))
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      m (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job : Nat) (cursor : Cursor) : m (Except Error MixedBlockCommitments.Result) := do
  match preflight cursor with
  | .error error => pure (.error error)
  | .ok plan =>
    match ← fingerprintM shaExchange job plan with
    | .error error => pure (.error error)
    | .ok fingerprint =>
      match ← headerM shaExchange job plan with
      | .error error => pure (.error error)
      | .ok header =>
        match ← Zcash.Primitives.Sha256.Batch.runDoubleIndexedM shaExchange job .transactions
            (legacyInputs 0 plan.transactions) with
        | .error error => pure (.error (.sha error))
        | .ok identities =>
          match ← projectTransactionsM blakeExchange job 0 plan.transactions identities with
          | .error error => pure (.error error)
          | .ok transactions =>
            let projection := plan.assemble fingerprint header transactions
            match ← Zcash.Commitments.TransactionMerkle.reduceBatchesM shaExchange job
                projection.transactionLeaves.length 0 false projection.transactionLeaves with
            | .error error => pure (.error (.transactionMerkle error))
            | .ok transactionTree =>
              match ← Zcash.Commitments.AuthorizationMerkle.reduceM blakeExchange job
                  projection.authorizationLeaves MixedBlockCommitments.maxPaddedLeaves with
              | .error error => pure (.error (.authorization error))
              | .ok authorizationRoot =>
                pure (.ok { projection, transactionTree, authorizationRoot })

end Zcash.Validation.Historical.MixedBlockCommitments.Staged
