module

public import Zcash.Pools.Sapling.NoteTree.CodecSpec
public import Zcash.Validation.Historical.MixedBlockProjectionSpec
public import Zcash.Validation.Historical.SaplingTreeOccurrenceSpec
public import Zcash.Validation.Historical.Types

@[expose] public section

namespace Zcash.Validation.Historical.SaplingTreeValidation

open Zcash.Pools.Sapling.NoteTree
open Zcash.Pools.Orchard.NoteTree (Frontier Represents capacity)
open Zcash.Pools.Sapling.Statement (encodeBase)
open SaplingTreeOccurrences (Occurrence orderedSource)
open Zcash.Network.Historical (Profile)

structure Input where
  parent : TreeState
  frontier : Frontier Node depth
  leaves : List Node
  initialRoot : Zcash.Types.Hash32

/-- The selected genesis bytes are retained exactly, not silently normalized. -/
def initialTree (profile : Profile) : TreeState :=
  ⟨profile.consensus.genesis.emptySaplingRoot, profile.consensus.genesis.emptySaplingFrontier, 0⟩

/-- Local checking establishes these facts without asserting a history for the
supplied frontier's nodes. -/
structure InputSource (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (input : Input) : Prop where
  parent : input.parent = prepared.before.sapling.current
  initialRoot : input.initialRoot = prepared.before.profile.consensus.genesis.emptySaplingRoot
  activation : prepared.before.sapling.active = false → input.parent = initialTree prepared.before.profile
  inactive : prepared.effective.sapling.active = false →
    prepared.before.sapling.active = false ∧ input.leaves = []
  format : Codec.Format input.parent.frontier input.frontier
  count : input.frontier.count = input.parent.leafCount
  commitments : input.leaves.map encodeBase =
    (orderedSource input.parent.leafCount projection.view).map Occurrence.value
  needed : input.leaves.length = prepared.saplingCommitments
  capacity : input.frontier.count + input.leaves.length ≤ capacity depth

/-- Representation is a separate historical witness, never reconstructed by
local root checking and not implied by equality of roots. -/
def TreeRepresents (pedersen : Pedersen) (leaves : List Node) (tree : TreeState) : Prop :=
  ∃ frontier : Frontier Node depth, Codec.Format tree.frontier frontier ∧
    tree.leafCount = leaves.length ∧ Represents (referenceMerge pedersen) uncommitted frontier leaves ∧
    tree.root = encodeBase (referenceRoot pedersen leaves)

/-- Both the published root and exact genesis serialization must agree with the
independently defined empty tree. This is not true for arbitrary Pedersen. -/
def InitialRootAgreement (pedersen : Pedersen) (profile : Profile) : Prop :=
  profile.consensus.genesis.emptySaplingRoot = encodeBase (referenceRoot pedersen []) ∧
  Codec.Format profile.consensus.genesis.emptySaplingFrontier none

end Zcash.Validation.Historical.SaplingTreeValidation
