module

public import Zcash.Experimental.NU8.Policy.Spec
public import Zcash.Experimental.NU8.Policy.SelectionExec
public import Zcash.Experimental.NU8.Policy.AdmissionExec
public import Zcash.Experimental.NU8.Policy.LimitsExec
public import Zcash.Experimental.NU8.Policy.SigopsExec
public import Zcash.Experimental.NU8.Authorization.LegacyExec
public import Zcash.Experimental.NU8.Block.Exec
public import Zcash.Experimental.NU8.Block.Resolver
public import Zcash.Validator.Outcome

@[expose] public section

namespace Zcash.Experimental.NU8.Policy
open Zcash.Transaction Zcash.Validation.Historical

open Zcash.Validator

inductive PreflightRule where
  | blockSize | empty | onTransaction (ordinal : Nat) (cause : TxRule)
  | oldPayload (ordinal : Nat) (cause : MixedBlockProjection.Error)
  | limits (cause : LimitRule) | sigops
  deriving DecidableEq, Repr

def PreflightRule.code : PreflightRule → String
  | .blockSize => "blockSize"
  | .empty => "empty"
  | .onTransaction _ cause => cause.code
  | .oldPayload .. => "payload"
  | .limits .description => "description"
  | .limits .orchard => "orchardLimit"
  | .limits .ironwood => "ironwoodLimit"
  | .limits .sapling => "saplingLimit"
  | .limits .shared => "sharedLimit"
  | .sigops => "sigops"

inductive AuthorizationFailure where
  | legacyScript (ordinal input : Nat) (cause : Zcash.Pools.Transparent.Script.VM.Failure)
  | pqScript (ordinal input : Nat) (cause : Zcash.Experimental.NU8.Authorization.PQ.VM.Failure)
  | legacyAssociation (cause : Zcash.Experimental.NU8.Authorization.Legacy.Error)
  | pqAssociation (cause : Zcash.Experimental.NU8.Authorization.PQ.Error)
  | association | unsupported
  deriving DecidableEq, Repr

def AuthorizationFailure.code : AuthorizationFailure → String
  | .legacyScript .. => "legacyScript"
  | .pqScript .. => "pqScript"
  | .unsupported => "unsupported"
  | .legacyAssociation _ | .pqAssociation _ | .association => "association"

inductive Failure where
  | selection (reason : SelectionError)
  | wire (cause : Block.Wire.Error)
  | v7Payload (ordinal : Nat) (cause : Zcash.Transaction.Digest.V7.SourceError)
  | quota (cause : Outcome.Quota)
  | preflight (rule : PreflightRule)
  | header (cause : Block.HeaderError)
  | buildProvider
  | resolverContext
  | resolverRequest (cause : Block.Resolver.Error)
  | resolver (cause : Coins.ResolverError)
  | authorization (cause : AuthorizationFailure)
  | resource (cause : ChargeFailure)
  deriving DecidableEq

structure Flight where
  context : Context
  plan : Block.Plan
  transactions : List Tx
  legacy : Nat

/-- Inspect all three maps before asking the digest owner for a supported
payload. An opaque, losslessly parsed extension is not a policy success. -/
def checkFormat (c : Context) : Block.Wire.Tx → Except TxRule Unit
  | .old (.v5 x) =>
    if V5.SelectsV5 x.version x.groupId then
      if x.branchId.toNat = c.branch then .ok () else .error .branch
    else .error .format
  | .old (.v6 x) =>
    if V6.SelectsV6 x.version x.groupId then
      if x.branchId.toNat = c.branch then .ok () else .error .branch
    else .error .format
  | .old _ => .error .format
  | .v7 v =>
    if v.header.Selected then
      if v.header.branch = c.branch then checkEnvelope v else .error .branch
    else .error .format

def inspectAll (f : α → Except ε Unit) : List α → Except ε Unit
  | [] => .ok ()
  | x :: xs => f x >>= fun _ => inspectAll f xs

def project : Block.Item → Except TxRule Tx
  | .old (.preV5 ..) => .error .format
  | .old (.v5 v _) => .ok (.old (.v5 (V5Projection.fields v)))
  | .old (.v6 v _) => .ok (.old (.v6 (V6Projection.fields v)))
  | .v7 _ v _ => .ok (.v7 v)

def inspectTx (c : Context) (p : Tx × Nat) : Except TxRule Unit :=
  admit c p.2 p.1 >>= fun _ => timing c.height c.time p.1

def transactionError (ordinal : Nat) (rule : TxRule) : Failure :=
  .preflight (.onTransaction ordinal rule)

def inspectFormat (c : Context) (p : Block.Wire.Tx × Nat) : Except Failure Unit :=
  (checkFormat c p.1).mapError (transactionError p.2)

def inspectTransaction (c : Context) (p : Tx × Nat) : Except Failure Unit :=
  (inspectTx c p).mapError (transactionError p.2)

def projectTransaction (p : Block.Item × Nat) : Except Failure Tx :=
  (project p.1).mapError (transactionError p.2)

def payloadError (budget : Nat) : Block.Error → Failure
  | .messageLimit _ => .quota {resource := .checkerBudget}
  | .v7 _ .budget => .quota {resource := .checkerBudget, available := some budget}
  | .v7 i cause => .v7Payload i cause
  | .oldAdmission ordinal cause => .preflight (.oldPayload ordinal cause)
  | _ => .buildProvider

def prepareTransaction (budget : Nat) (p : Block.Wire.Tx × Nat) : Except Failure Block.Item :=
  (Block.prepare budget p).mapError (payloadError budget)

def wireError (cap : Nat) : Block.Wire.Error → Failure
  | .resourceRefused => .quota {resource := .wireCount, available := some cap}
  | e => .wire e

def treeQuota (count : Nat) : Failure :=
  .quota ⟨.checkerBudget, some count.nextPowerOfTwo, some MixedBlockCommitments.maxPaddedLeaves, none⟩

/-- The order matters: a known format or budget refusal needs no hash, coin
resolution, history update or native provider. The staged and mathematical
paths both consume this plan; no second frame or caller-selected manifest. -/
def preflight (d : Deployment) (q : Block.Input) : Except Failure Flight := do
  if q.cursor.remaining > 2_000_000 then throw (.preflight .blockSize)
  let view ← (Block.Wire.decodeExactWithBudget q.countBudget q.cursor).mapError (wireError q.countBudget)
  let c ← (select d q.cursor view.header).mapError .selection
  if view.transactions.isEmpty then throw (.preflight .empty)
  if view.transactions.length.nextPowerOfTwo > MixedBlockCommitments.maxPaddedLeaves then
    throw (treeQuota view.transactions.length)
  let indexed := view.transactions.zipIdx
  inspectAll (inspectFormat c) indexed
  let items ← indexed.mapM (prepareTransaction q.budget)
  let xs ← items.zipIdx.mapM projectTransaction
  inspectAll (inspectTransaction c) xs.zipIdx
  (checkLimits xs).mapError (.preflight ∘ .limits)
  let cost := staticLegacy xs
  if cost > c.maxSigops then throw (.preflight .sigops)
  return ⟨c, ⟨view,items⟩, xs, cost⟩

end Zcash.Experimental.NU8.Policy
