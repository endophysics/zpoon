import Zcash.Validation.Historical.Ironwood.Selected
import Zcash.Primitives.Ironwood.PostNu63

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Ironwood
open Zcash.Pools.Orchard.Statement (GroupOps)
open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization

variable {group : GroupOps} {decoder : PointDecoder} {hash : Blake2b256.Interpretation}
  {algorithms : Algorithms} {source : Occurrence} {prepared : Prepared}
  {projection : MixedBlockProjection.Projection} {raw : ByteArray} {receipts : List Receipt} {plan : Plan}

/-- The ordinary acceptance proof, with its own spend and binding checks,
remains part of the result. A negative comparison is not consensus invalidity. -/
structure FormalUse (group : GroupOps) (decoder : PointDecoder) (hash : Blake2b256.Interpretation)
    (algorithms : Algorithms) (source : Occurrence) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) (raw : ByteArray) (receipts : List Receipt)
    (plan : Plan) : Prop extends SelectedUse group decoder hash algorithms source prepared projection raw receipts plan where
  formal : (input source plan).Accepted postNu63

theorem SelectedUse.check_iff
    (selected : SelectedUse group decoder hash algorithms source prepared projection raw receipts plan) :
    (input source plan).check selected.supported postNu63 = true ↔
      FormalUse group decoder hash algorithms source prepared projection raw receipts plan := by
  rw [Input.check_iff]
  exact ⟨fun h => ⟨selected, h⟩, fun h => h.formal⟩

end Zcash.Validation.Historical.Ironwood
