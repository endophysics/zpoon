import Zcash.Validator.Historical.CorrespondenceReadback
import Zcash.Validator.Historical.Capacity
import Zcash.Validator.Historical.ReachableHistory
import Zcash.Validator.Historical.ReachableTrees
import Zcash.Runtime.Historical.LocalAuthorizedRead
import Zcash.Runtime.Historical.LocalRepresentedRead

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe Zcash.Runtime.Historical.BranchProbe.LocalSource
open WorkerReplay

/-- Parent frontier and history interpretation. All authorization checks
are recovered from the actual checked scope, not supplied by the caller. -/
structure ParentRead (parent : State) (input : Input) : Prop where
  sprout : SproutConstruction.ParentFrontiers parent.sprout
  note : NoteParent parent
  history : HistoryReadDomain parent input

/-- Immutable evidence from the original opening. No condition on a later
parent, candidate block, or result of applying that block is required. -/
def Founded (root : State) : Prop :=
  ∃ profile raw, LocalHeader.GenesisSource profile raw root ∧ RawLocalOpening.EmptyCaches profile

theorem founded_of_opening {sdk profile raw root} (source : Opening sdk profile raw)
    (genesis : LocalHeader.GenesisSource profile raw root) : Founded root :=
  ⟨profile, raw, genesis, source.caches⟩

/-- The active controller and *every* retained contender can be read for
any proposed next input, not just for the one used to construct the path. -/
structure RegistryRead (i : Index) : Prop where
  active : ∀ input, ParentRead i.state input
  retained : ∀ tip ∈ i.book.tips, ∀ input, ParentRead tip.path.state input

theorem CheckedPath.parentRead {sdk p root path input} (checked : CheckedPath sdk p root path)
    (selected : StartupSelection sdk p) (founded : Founded root) : ParentRead path.state input := by
  obtain ⟨profile,raw,genesis,caches⟩ := founded
  obtain ⟨sprout,note⟩ := checked.parentTrees selected genesis caches
  exact ⟨sprout,note,checked.historyReadDomain genesis⟩

theorem Registry.read {sdk root i} (registry : Registry sdk root i)
    (selected : Nonempty (StartupSelection sdk i.provider)) (founded : Founded root) :
    RegistryRead i := by
  obtain ⟨startup⟩ := selected
  exact ⟨fun _ => registry.active.parentRead startup founded,
    fun tip mem _ => (registry.tips tip mem).parentRead startup founded⟩

theorem LiveAt.registryRead {memory sdk root h i s} (live : LiveAt memory sdk root h i s)
    (founded : Founded root) : RegistryRead i :=
  live.registry.read live.selection founded

theorem CutAt.registryRead {memory sdk root cut i s} (saved : CutAt memory sdk root cut i s)
    (founded : Founded root) : RegistryRead i :=
  saved.registry.read saved.selection founded

theorem LiveAt.parentRead {memory sdk root h i s x path} (live : LiveAt memory sdk root h i s)
    (founded : Founded root) (received : ReceivedAt h i x path) : ParentRead path.state x.source :=
  (live.registryRead founded).retained _ (findTip_member received.parent) x.source

/-- A validation output corresponds to an original source successor only
when the actual returned token identifies this rank, parent, and input. -/
def ValidationSuccess (x : Submission) (child : State) (out : Except Error Retained) : Prop :=
  ∃ r, out = .ok r ∧ RetainedSuccessor x child r

/-- The modeled execution evidence supplies source validity at the actual
returned retained child. Parent invariants are recovered from the received
rank in the live registry; no successful source condition or `CheckHost`
is needed to invert the operation. -/
theorem validate_success_sound {memory sdk root h i s t x path r budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (founded : Founded root)
    (finish : Finalize memory s h i (checkWith x budget))
    (actual : validate h x budget s = .ok (.ok r) t) :
    RetainedSuccessor x r.state r ∧ Valid sdk path.state x.source r.state := by
  obtain ⟨selected⟩ := current.selection
  have semantic := current.parentRead founded received
  obtain ⟨checked,ran,retained⟩ := validate_retained_readback current received finish actual
  have prior := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  have source := allowed_of_checked_authorized selected ran semantic.sprout semantic.note semantic.history prior actionReaderSound
  exact ⟨⟨retained.rank,retained.parent,retained.source,rfl⟩,retained.state.symm ▸ source⟩

/-- Adequately supplied source validity returns the exact retained token and
live continuation at the same world, without installing the contender. -/
theorem validate_source_complete {memory sdk root h i s x path child}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : Valid sdk path.state x.source child)
    (host : CheckHost memory s sdk h i x path child source)
    (finish : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t =>
      ∃ r j, out = .ok r ∧ RetainedSuccessor x child r ∧
        ValidatedAt memory sdk root h i j x path child r t) := by
  refine (validate_complete current received source host finish).weaken ?_
  rintro _ _ ⟨r,j,out,success⟩
  obtain ⟨_,_,rank,parent,original,state,_⟩ := ‹ValidatedAt _ _ _ _ _ _ _ _ _ _ _›
  exact ⟨r,j,out,⟨rank,parent,original,state⟩,success⟩

/-- Two-sided correspondence at an arbitrary observed return with positive allowance.
The resource/host contract is required only in the completeness direction,
and describes primitive service at the reached sites under source validity.
Neither supportedness nor success is a disjunction of source verdicts. -/
theorem validate_correspondence {memory sdk root h i s t x path out child budget}
    (positive : 0 < budget) (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (founded : Founded root)
    (host : ∀ source : Valid sdk path.state x.source child, BudgetCheckHost memory s sdk h i x path child source budget)
    (finish : Finalize memory s h i (checkWith x budget))
    (actual : validate h x budget s = .ok out t) :
    ValidationSuccess x child out ↔ Valid sdk path.state x.source child := by
  constructor
  · rintro ⟨r,rfl,observed⟩
    exact observed.state ▸ (validate_success_sound current received founded finish actual).2
  · intro source
    obtain ⟨_,u,ran,r,j,rfl,_,token⟩ := validate_positive_budget current received positive source (host source) finish
    exact ⟨r,(EST.Out.ok.inj (actual.symm.trans ran)).1,token.rank,token.parent,token.bytes,token.state⟩

end Zcash.Validator.Historical.Proofs
