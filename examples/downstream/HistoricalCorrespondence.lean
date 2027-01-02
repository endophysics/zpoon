import Zcash.Validator.Historical.Correspondence

namespace Downstream.HistoricalCorrespondence

open Zcash.Validator.Historical Zcash.Validator.Historical.Proofs

/-- A downstream client can interpret the exact retained token returned by
`validate` without unpacking a handle, worker result, or receipt array. -/
theorem checkedToken {memory sdk root h i s t x path r budget}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (semantic : ParentRead path.state x.source)
    (finish : Finalize memory s h i (checkWith x budget))
    (returned : validate h x budget s = .ok (.ok r) t) :
    r.parent = some x.parent ∧ r.source = some x.source ∧
      Valid sdk path.state x.source r.state := by
  obtain ⟨observed,valid⟩ := validate_success_sound live received semantic finish returned
  exact ⟨observed.parent,observed.source,valid⟩

/-- The answer can be either an error or a retained token. The success
criterion is equivalent to source validity at the proposed child. -/
example {memory sdk root h i s t x path out child budget}
    (positive : 0 < budget) (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (semantic : ParentRead path.state x.source)
    (resources : ∀ source : Valid sdk path.state x.source child, BudgetCheckHost memory s sdk h i x path child source budget)
    (finish : Finalize memory s h i (checkWith x budget))
    (returned : validate h x budget s = .ok out t) :
    ValidationSuccess x child out ↔ Valid sdk path.state x.source child :=
  validate_correspondence positive live received semantic resources finish returned

end Downstream.HistoricalCorrespondence
