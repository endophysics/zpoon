module

public import Zcash.Validation.Historical.NoteTreeValidationSpec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Orchard.Statement (encodeBase)
open NoteTreeOccurrences (Pool Occurrence orderedSource)
open NoteTreeValidation (TreeRepresents)

/-- A proof witness for the append that occurred in one owning pool. No
prior history is recovered from the bytes and no uniqueness follows from
root equality. -/
def SourceTreeExtension (sinsemilla : Sinsemilla) (pool : Pool)
    (projection : MixedBlockProjection.Projection) (before after : TreeState)
    (earlier : List Node) : Prop :=
  ∃ appended : List Node,
    appended.map encodeBase = (orderedSource pool before.leafCount projection.view).map Occurrence.value ∧
    TreeRepresents sinsemilla (earlier ++ appended) after ∧
    after.leafCount = before.leafCount + appended.length

end Zcash.Validation.Historical.MixedBlockValidation
