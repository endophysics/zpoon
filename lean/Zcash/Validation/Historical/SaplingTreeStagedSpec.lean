module

public import Zcash.Pools.Sapling.NoteTree.Spec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingTreeStaged

open Zcash.Types Zcash.Pools.Sapling.NoteTree
open Zcash.Pools.Orchard.NoteTree (Call)

/-- A position names the rightmost leaf during reconstruction, or the new
leaf causing a carry. Empty-subtree calls are not stored pool state. -/
inductive Site where
  | empty
  | parent (position : Nat)
  | append (position : Nat)
  | next (position : Nat)
  deriving DecidableEq, Repr

def Site.position : Site → Nat
  | .empty => 0
  | .parent pos | .append pos | .next pos => pos

abbrev CompressionCall := Call Node Site depth

structure Context where
  job : Nat
  candidate : Hash32
  parent : Hash32
  rawSha256 : Hash32
  deriving DecidableEq

/-- The Sapling channel fixes the pool, domain and packing. The two
canonical children and the bottom-up level determine every message bit. -/
structure Request where
  context : Context
  round : Nat
  call : CompressionCall
  deriving DecidableEq

structure Reply where
  echo : Request
  result : Node

inductive Error where
  | requestLimit
  | roundLimit
  | malformedReply
  | association
  | cardinality
  | transportFailure
  | nativeRefusal
  deriving DecidableEq, Repr

def Truthful (pedersen : Pedersen) (exchange : Request → Except Error (List Reply)) : Prop :=
  ∀ request replies, exchange request = .ok replies →
    ∀ reply ∈ replies, reply.echo = request →
      reply.result = pedersen domain
        (sourceMessage (layer request.call.level) request.call.left request.call.right)

end Zcash.Validation.Historical.SaplingTreeStaged
