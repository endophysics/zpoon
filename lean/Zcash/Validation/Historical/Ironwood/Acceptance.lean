import Zcash.Validation.Historical.Ironwood.Formal
import Zcash.Validation.Historical.Ironwood.Replay

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Ironwood

open Zcash.Types Zcash.Pools.Orchard.Statement Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Chain.Historical Zcash.Validation.Historical.Ironwood.Replay

/-- Use a comparison only for the occurrence that owns its source. The pool
label is not recoverable from a scalar matrix. The index and original bytes
stay in the accepted certificate even when a duplicate matrix occurs. -/
theorem SelectedUse.fromReplay {group : GroupOps} {decoder : PointDecoder}
    {hash : Blake2b256.Interpretation} {algorithms : Algorithms} {source : Occurrence}
    {prepared : Prepared} {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    {receipts : List Receipt} {plan : Plan}
    (selected : SelectedUse group decoder hash algorithms source prepared projection raw receipts plan)
    {s : Source} {tap : Boundary} (pool : s.pool = match source.pool with
      | .orchard => "orchard" | .ironwood => "ironwood")
    (original : s.input = some (input source plan)) (checked : run s tap = .formalAccept) :
    FormalUse group decoder hash algorithms source prepared projection raw receipts plan ∧
      tap.matchesInput (input source plan) = true ∧ tap.description = postNu63.description ∧
      tap.Transcript ∧ s.pool = (match source.pool with | .orchard => "orchard" | .ironwood => "ironwood") := by
  obtain ⟨b, hb, _, columns, key, transcript, accepted⟩ := run_sound checked
  have same := Option.some.inj (hb.symm.trans original)
  subst b
  exact ⟨⟨selected, accepted⟩, columns, key, transcript, pool⟩

end Zcash.Validation.Historical.Ironwood
