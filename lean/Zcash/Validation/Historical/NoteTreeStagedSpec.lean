module

public import Zcash.Pools.Orchard.NoteTree.Spec
public import Zcash.Validation.Historical.NoteTreeOccurrenceSpec

@[expose] public section

namespace Zcash.Validation.Historical.NoteTreeStaged

open Zcash.Types Zcash.Pools.Orchard.NoteTree
open NoteTreeOccurrences (Pool)

/-- Shared padding belongs to the interpretation, not one pool's state.
All state-dependent calls carry the owner and rightmost or newly appended
position, even if the children are identical to another pool's. -/
inductive Site where
  | empty
  | parent (pool : Pool) (position : Nat)
  | append (pool : Pool) (position : Nat)
  | next (pool : Pool) (position : Nat)
  deriving DecidableEq, Repr

def Site.position : Site → Nat
  | .empty => 0
  | .parent _ pos | .append _ pos | .next _ pos => pos

abbrev CompressionCall := Call Node Site depth

structure Context where
  job : Nat
  candidate : Hash32
  parent : Hash32
  rawSha256 : Hash32
  deriving DecidableEq

structure Request where
  context : Context
  round : Nat
  call : CompressionCall
  deriving DecidableEq

structure Reply where
  echo : Request
  result : Option Node

inductive Error where
  | requestLimit
  | roundLimit
  | malformedReply
  | association
  | cardinality
  | transportFailure
  | nativeRefusal
  deriving DecidableEq, Repr

/-- Echo, shape, and canonicality are not evidence of primitive truth. In
particular an exceptional result must be the interpreted `none`. -/
def Truthful (sinsemilla : Sinsemilla)
    (exchange : Request → Except Error (List Reply)) : Prop :=
  ∀ request replies, exchange request = .ok replies →
    ∀ reply ∈ replies, reply.echo = request →
      reply.result = sinsemilla domain
        (sourceMessage (layer request.call.level) request.call.left request.call.right)

end Zcash.Validation.Historical.NoteTreeStaged
