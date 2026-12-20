module

public import Zcash.Experimental.NU8.Policy.Spec
public import Zcash.Experimental.NU8.Policy.SelectionExec
public import Zcash.Experimental.NU8.Policy.AdmissionExec
public import Zcash.Experimental.NU8.Policy.LimitsExec
public import Zcash.Experimental.NU8.Policy.SigopsExec
public import Zcash.Experimental.NU8.Block.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Policy
open Zcash.Transaction Zcash.Validation.Historical

inductive Failure where
  | selection (reason : SelectionError)
  | preflight (reason : String)
  | header (reason : String)
  | resolver (reason : String)
  | authorization (reason : String)
  | resource (reason : String)

structure Flight where
  context : Context
  plan : Block.Plan
  transactions : List Tx
  legacy : Nat

/-- Inspect all three maps before asking the digest owner for a supported
payload. An opaque, losslessly parsed extension is not a policy success. -/
def checkFormat (c : Context) : Block.Wire.Tx → Except String Unit
  | .old (.v5 x) =>
    if V5.SelectsV5 x.version x.groupId then
      if x.branchId.toNat = c.branch then .ok () else .error "branch"
    else .error "format"
  | .old (.v6 x) =>
    if V6.SelectsV6 x.version x.groupId then
      if x.branchId.toNat = c.branch then .ok () else .error "branch"
    else .error "format"
  | .old _ => .error "format"
  | .v7 v =>
    if v.header.Selected then
      if v.header.branch = c.branch then checkEnvelope v else .error "branch"
    else .error "format"

def inspectAll (f : α → Except String Unit) : List α → Except String Unit
  | [] => .ok ()
  | x :: xs => f x >>= fun _ => inspectAll f xs

def project : Block.Item → Except String Tx
  | .old (.preV5 ..) => .error "format"
  | .old (.v5 v _) => .ok (.old (.v5 (V5Projection.fields v)))
  | .old (.v6 v _) => .ok (.old (.v6 (V6Projection.fields v)))
  | .v7 _ v _ => .ok (.v7 v)

def inspectTx (c : Context) (p : Tx × Nat) : Except String Unit :=
  admit c p.2 p.1 >>= fun _ => timing c.height c.time p.1

def payloadError : Block.Error → String
  | .messageLimit .. | .v7 _ .budget => "messageBudget"
  | _ => "payload"

def wireError : Block.Wire.Error → String
  | .resourceRefused => "countBudget"
  | _ => "wire"

/-- The order matters: a known format or budget refusal needs no hash, coin
resolution, history update or native provider. The staged and mathematical
paths both consume this plan; no second frame or caller-selected manifest. -/
def preflight (d : Deployment) (q : Block.Input) : Except Failure Flight := do
  if q.cursor.remaining > 2_000_000 then throw (.preflight "blockSize")
  let view ← (Block.Wire.decodeExactWithBudget q.countBudget q.cursor).mapError (.preflight ∘ wireError)
  let c ← (select d q.cursor view.header).mapError .selection
  if view.transactions.isEmpty then throw (.preflight "empty")
  if view.transactions.length.nextPowerOfTwo > MixedBlockCommitments.maxPaddedLeaves then
    throw (.preflight "treeBudget")
  (inspectAll (checkFormat c) view.transactions).mapError .preflight
  let items ← (view.transactions.zipIdx.mapM (Block.prepare q.budget)).mapError (.preflight ∘ payloadError)
  let xs ← (items.mapM project).mapError .preflight
  (inspectAll (inspectTx c) xs.zipIdx).mapError .preflight
  (checkLimits xs).mapError .preflight
  let cost := staticLegacy xs
  if cost > c.maxSigops then throw (.preflight "sigops")
  return ⟨c, ⟨view,items⟩, xs, cost⟩

end Zcash.Experimental.NU8.Policy
