module

public import Zcash.Transaction.V7.Shielded.Sites
public import Zcash.Transaction.Digest.V7.Types

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives.Blake2b256
open Zcash.Transaction.V7.Shielded

/-- The site owns both the metadata and the raw 64-byte signature interval.
Only the latter goes into the signature primitive. -/
structure SignedSite where
  site : UseSite
  message : Digest
  deriving DecidableEq

def SignedSite.signature (s : SignedSite) : ByteArray :=
  s.site.record.signature.extract s.site.owner.authCursor.bytes

structure Spend where
  effect : Zcash.Pools.Sapling.WireV5.Spend.View
  proof : Span
  auth : SignedSite
  deriving DecidableEq

structure Output where
  effect : Zcash.Pools.Sapling.WireV5.Output.View
  proof : Span
  deriving DecidableEq

structure Action where
  effect : Zcash.Pools.Orchard.WireV5.Action.View
  auth : SignedSite
  deriving DecidableEq

structure SaplingPlan where
  source : Owned Sapling.View
  spends : List Spend
  outputs : List Output
  binding : SignedSite
  deriving DecidableEq

structure ActionPlan where
  pool : Pool
  source : Owned Protocol.View
  actions : List Action
  binding : SignedSite
  deriving DecidableEq

inductive Bundle where
  | sapling (plan : SaplingPlan)
  | protocol (plan : ActionPlan)
  deriving DecidableEq

inductive Role where
  | spendProof (index : Nat)
  | spendSignature (index : Nat)
  | outputProof (index : Nat)
  | aggregateProof
  | actionSignature (index : Nat)
  | binding
  deriving DecidableEq, Repr

/-- Each primitive has one typed argument. An Action aggregate has one
matrix, not a purported verdict per Action. Keys are derived from commitments
and the owned delta, never supplied by a caller. -/
inductive Arguments where
  | proof (instances : List (List Hash32)) (bytes : ByteArray)
  | signature (key : Hash32) (message : Digest) (bytes : ByteArray)
  deriving DecidableEq

structure Call where
  role : Role
  args : Arguments
  deriving DecidableEq

structure Receipt where
  call : Call
  accepted : Bool
  deriving DecidableEq

def Bundle.owner : Bundle → Owner
  | .sapling p => p.source.owner
  | .protocol p => p.source.owner

def Bundle.typeId : Bundle → Nat
  | .sapling _ => 2
  | .protocol p => p.pool.typeId

def Bundle.roles : Bundle → List Role
  | .sapling p =>
    p.spends.zipIdx.flatMap (fun (_,i) => [.spendProof i, .spendSignature i]) ++
    p.outputs.zipIdx.map (fun (_,i) => .outputProof i) ++ [.binding]
  | .protocol p => .aggregateProof :: (p.actions.zipIdx.map (fun (_,i) => .actionSignature i) ++ [.binding])

end Zcash.Experimental.NU8.Authorization.Shielded
