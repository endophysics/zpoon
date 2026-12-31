module

public import Zcash.Experimental.NU8.Block.Exec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Staged
open Zcash.Primitives Zcash.Commitments Zcash.Validation.Historical
open Zcash.Types (Hash32)

abbrev ShaExchange := List Sha256.Batch.Request → List Sha256.Batch.Reply
abbrev BlakeExchange := List Blake2b256.Batch.Request → List Blake2b256.Batch.Reply

/-- The selected job is a channel boundary as well as a required reply echo. -/
def shaChannel (job : Nat) (send : ShaExchange) : ShaExchange := fun requests =>
  if requests.all (·.job == job) then send requests else []

def blakeChannel (job : Nat) (send : BlakeExchange) : BlakeExchange := fun requests =>
  if requests.all (·.job == job) then send requests else []

/-- V7 exposes a fallible transport. Only associated replies are delivered;
rejection precedes formation of any dependent message. -/
def deliver (send : BlakeExchange) : Zcash.Transaction.Digest.V7.Staged.Exchange := fun requests =>
  let replies := send requests
  match Blake2b256.Batch.check requests replies with
  | .error _ => .error ()
  | .ok _ => .ok replies

open Zcash.Transaction in
def projectRow (sha : ShaExchange) (blake : BlakeExchange) (job : Nat) :
    Item × Nat → Except Error Row
  | (.old (.preV5 v domain bounded), i) => do
    let c := SupportedBlockProjection.restrictedCursor v
    let id ← (Sha256.Batch.runDoubleAtM (m := Id) sha job .transactions i
      (Identity.PreV5.originalBytes c)).mapError Error.sha
    let t := SupportedProjection.fields (fun _ => id) c v domain bounded
    return ⟨i, (Wire.Tx.old v).source, .old t, AuthorizationMerkle.preV5Leaf⟩
  | (.old (.v5 v admission), i) => do
    let scope : Digest.V5.Staged.Scope :=
      { job, occurrence := i, index := 0, signingRequest := none, version := some 5 }
    let id ← (Digest.V5.Staged.runSelectedM (m := Id) blake scope (Identity.V5.tree v)).mapError (.oldProvider i)
    let auth ← (Digest.V5.Staged.runSelectedM (m := Id) blake scope
      (AuthorizationCommitment.V5.tree v)).mapError (.oldProvider i)
    return row5 i v admission id auth
  | (.old (.v6 v admission), i) => do
    let scope := Digest.V6.Staged.scope job i 0 none
    let id ← (Digest.V5.Staged.runSelectedM (m := Id) blake scope (Identity.V6.tree v)).mapError (.oldProvider i)
    let auth ← (Digest.V5.Staged.runSelectedM (m := Id) blake scope
      (AuthorizationCommitment.V6.tree v)).mapError (.oldProvider i)
    return row6 i v admission id auth
  | (.v7 original v roots, i) => do
    let out ← (Digest.V7.runPlan (deliver blake) ⟨job, i⟩ roots roots.required).mapError (.v7Provider i)
    return ⟨i, (Wire.Tx.v7 original).source, .v7 v out, V6ComputedProjection.hash32 out.auth⟩

def build (sha : ShaExchange) (blake : BlakeExchange) (job : Nat) (plan : Plan) :
    Except Error Result := do
  let fingerprint ← (Sha256.Batch.runSingleDigestM (m := Id) sha job .blockFingerprint 0
    (BlockProjection.originalBlockBytes plan.view)).mapError Error.sha
  let header ← (Sha256.Batch.runDoubleAtM (m := Id) sha job .blockHeader 0
    (BlockProjection.originalHeaderBytes plan.view.header)).mapError Error.sha
  let rows ← plan.items.zipIdx.mapM (projectRow sha blake job)
  let ids := rows.map Row.txid
  let tree ← (TransactionMerkle.reduceBatchesM (m := Id) sha job ids.length 0 false ids).mapError Error.tree
  let auth ← (AuthorizationMerkle.reduceM (m := Id) blake job (rows.map Row.authorization)
    MixedBlockCommitments.maxPaddedLeaves).mapError Error.authorization
  return ⟨plan.view, MixedBlockProjection.fingerprintValue fingerprint, header, rows, tree, auth⟩

def decode (sha : ShaExchange) (blake : BlakeExchange) (q : Input) : Except Error Result :=
  preflight q >>= build (shaChannel q.job sha) (blakeChannel q.job blake) q.job

def combined (blake : BlakeExchange) (job : Nat) (ctx : Context) (r : Result) : Except Error Hash32 :=
  (HistoryAuthorization.combineM (m := Id) (blakeChannel job blake) job ctx.history
    r.authorizationRoot).mapError Error.combined

/-- Concrete BLAKE, still interpreted SHA. No native provider is selected. -/
def localBlake : BlakeExchange := fun requests =>
  requests.map fun req => ⟨req, (Blake2b256.hash req.personalization req.input).val⟩

def localHash (sha : ShaExchange) (q : Input) : Except Error Result := decode sha localBlake q

end Zcash.Experimental.NU8.Block.Staged
