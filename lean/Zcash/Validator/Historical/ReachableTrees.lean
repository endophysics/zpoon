import Zcash.Validator.Historical.FacadeSession
import Zcash.Runtime.Historical.LocalReachableTrees

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical.BranchProbe Zcash.Runtime.Historical.BranchProbe.LocalSource
open Zcash.Validation.Historical

/-- The selected local tree interpretations hold for this actual checked
path, whether active, a retained contender, or replaced by checked replay.
Only the founding cache agreement is supplied, not a parent interpretation. -/
theorem CheckedPath.parentTrees {sdk p root path profile raw} (checked : CheckedPath sdk p root path)
    (selected : StartupSelection sdk p) (genesis : LocalHeader.GenesisSource profile raw root)
    (caches : RawLocalOpening.EmptyCaches profile) :
    SproutConstruction.ParentFrontiers path.state.sprout ∧ NoteParent path.state :=
  parentTrees_of_suffix selected checked.source.records
    (fun e mem => checked.observed e (List.mem_reverse.mp mem)) (parentTrees_of_genesis genesis caches)

/-- Incumbent and all checked tips use the same canonical root. Rewind and
ownership transfer need no separate frontier evidence: their returned
registry already records the checked ancestry of each surviving path. -/
theorem Registry.parentTrees {sdk root i profile raw} (registry : Registry sdk root i)
    (selected : StartupSelection sdk i.provider) (genesis : LocalHeader.GenesisSource profile raw root)
    (caches : RawLocalOpening.EmptyCaches profile) :
    (SproutConstruction.ParentFrontiers i.state.sprout ∧ NoteParent i.state) ∧
      ∀ tip ∈ i.book.tips, SproutConstruction.ParentFrontiers tip.path.state.sprout ∧ NoteParent tip.path.state :=
  ⟨registry.active.parentTrees selected genesis caches,
    fun tip mem => (registry.tips tip mem).parentTrees selected genesis caches⟩

end Zcash.Validator.Historical.Proofs
