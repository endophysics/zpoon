module

public import Zcash.Pools.Orchard.NoteTree.CodecSpec
public import Zcash.Validation.Historical.MixedBlockProjectionSpec
public import Zcash.Validation.Historical.NoteTreeOccurrenceSpec
public import Zcash.Validation.Historical.Types

@[expose] public section

namespace Zcash.Validation.Historical.NoteTreeValidation

open Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Orchard.Statement (encodeBase)
open NoteTreeOccurrences (Pool Occurrence orderedSource)

structure Input where
  pool : Pool
  parent : TreeState
  frontier : Frontier Node depth
  leaves : List Node

structure Inputs where
  orchard : Option Input
  ironwood : Option Input

@[inline] def Pool.parent : Pool → State → NotePoolState
  | .orchard, state => state.orchard
  | .ironwood, state => state.ironwood

@[inline] def Pool.active : Pool → Prepared → Bool
  | .orchard, prepared => prepared.era.hasOrchard
  | .ironwood, prepared => prepared.era.hasIronwood

@[inline] def Pool.commitments : Pool → Prepared → Nat
  | .orchard, prepared => prepared.orchardCommitments
  | .ironwood, prepared => prepared.ironwoodCommitments

/-- Local geometry and full original occurrence readback, not a claim that
the parent compressed nodes have any particular historical preimages. -/
structure InputSource (pool : Pool) (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (input : Input) : Prop where
  owner : input.pool = pool
  parent : input.parent = (Pool.parent pool prepared.before).current
  activation : (Pool.parent pool prepared.before).active = false → input.parent = emptyOrchardState.current
  format : Codec.Format input.parent.frontier input.frontier
  count : input.frontier.count = input.parent.leafCount
  commitments : input.leaves.map encodeBase =
    (orderedSource pool input.parent.leafCount projection.view).map Occurrence.value
  needed : input.leaves.length = Pool.commitments pool prepared
  capacity : input.frontier.count + input.leaves.length ≤ capacity depth

/-- The witness is for reasoning about an accepted step; a validator stores
only the byte encoding, count and root. No past commitments are replayed. -/
def TreeRepresents (sinsemilla : Sinsemilla) (leaves : List Node) (tree : TreeState) : Prop :=
  ∃ frontier : Frontier Node depth, Codec.Format tree.frontier frontier ∧
    tree.leafCount = leaves.length ∧ Represents (referenceMerge sinsemilla) uncommitted frontier leaves ∧
    tree.root = encodeBase (interval (referenceMerge sinsemilla) uncommitted depth leaves)

def InitialRootAgreement (sinsemilla : Sinsemilla) : Prop :=
  encodeBase (interval (referenceMerge sinsemilla) uncommitted depth []) =
    Zcash.Pools.Orchard.Historical.emptyRoot

end Zcash.Validation.Historical.NoteTreeValidation
