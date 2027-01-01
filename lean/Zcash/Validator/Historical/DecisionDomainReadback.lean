import Zcash.Validator.Historical.DecisionDomain
import Zcash.Validator.Historical.Correspondence

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical.BranchProbe
open WorkerReplay

/-- For any fresh dedicated-local check on the independent readback domain,
absence of an allowed successor excludes a checked return. Unlike
`validate_no_allowed`, this broader exclusion does not force the error
category or assert that an interrupted host returns at all. -/
theorem no_allowed_excludes_checked {memory sdk root h i s x path}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (meaning : ParentRead path.state x.source)
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    ¬ ∃ r t, validate h x 1 s = .ok (.ok r) t := by
  rintro ⟨r,t,actual⟩
  obtain ⟨selected⟩ := current.selection
  obtain ⟨checked,ran⟩ := validate_worker_checked current received actual
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  exact no ⟨(recorded checked).after,LocalSource.allowed_of_checked_authorized selected ran
    meaning.sprout meaning.note meaning.history invariant LocalSource.actionReaderSound⟩

end Zcash.Validator.Historical.Proofs
