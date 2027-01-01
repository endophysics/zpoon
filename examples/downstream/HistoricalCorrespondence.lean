import Zcash.Validator.Historical.Correspondence

namespace Downstream.HistoricalCorrespondence

open Zcash.Validator.Historical Zcash.Validator.Historical.Proofs
open Zcash.Runtime.Historical.BranchProbe.LocalSource (ReadAssumptions)

/-- A downstream client can interpret the exact retained token returned by
`validate` without unpacking a handle, worker result, or receipt array. -/
theorem checkedToken {memory sdk root h i s t x path r}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (semantic : ReadAssumptions sdk path.state x.source)
    (finish : Finalize memory h i (checkCommand x))
    (returned : validate h x 1 s = .ok (.ok r) t) :
    r.parent = some x.parent ∧ r.source = some x.source ∧
      Valid sdk path.state x.source r.state := by
  obtain ⟨observed,valid⟩ := validate_success_sound live received semantic finish returned
  exact ⟨observed.parent,observed.source,valid⟩

/-- The answer can be either an error or a retained token. The success
criterion is equivalent to source validity at the proposed child. -/
example {memory sdk root h i s t x path out child}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (semantic : ReadAssumptions sdk path.state x.source)
    (resources : ∀ source : Valid sdk path.state x.source child, CheckHost memory sdk h i x path child source)
    (finish : Finalize memory h i (checkCommand x))
    (returned : validate h x 1 s = .ok out t) :
    ValidationSuccess x child out ↔ Valid sdk path.state x.source child :=
  validate_correspondence live received semantic resources finish returned

end Downstream.HistoricalCorrespondence
