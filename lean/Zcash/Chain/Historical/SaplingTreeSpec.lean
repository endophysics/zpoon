module

public import Zcash.Validation.Historical.SaplingTreeValidationSpec
public import Zcash.Validation.Historical.MixedBlockValidationSpec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Pools.Sapling.NoteTree
open Zcash.Pools.Sapling.Statement (encodeBase)
open SaplingTreeValidation (TreeRepresents)
open SaplingTreeOccurrences (orderedSource Occurrence)

/-- The order comes from the original output inventory. Only the prior
sequence is a witness supplied by the consumer, not the new leaves or root. -/
def SourceSaplingExtension (pedersen : Pedersen) (earlier : List Node)
    (before : TreeState) (projection : MixedBlockProjection.Projection) (after : TreeState) : Prop :=
  ∃ appended : List Node,
    appended.map encodeBase = (orderedSource before.leafCount projection.view).map Occurrence.value ∧
    TreeRepresents pedersen (earlier ++ appended) after ∧
    after.leafCount = before.leafCount + appended.length ∧
    (appended = [] → after = before)

end Zcash.Validation.Historical.MixedBlockValidation
