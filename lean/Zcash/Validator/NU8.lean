import Zcash.Validator.NU8Core
import Zcash.Validation.Historical.Ironwood.LocalDecision

namespace Zcash.Validator.NU8

export NU8Core (Execution Authorization BatchBudget Config Error Rejection WireFailure Accounting Phase Observation Retained
  Submission Ticket Delivery Publication checkpoint openCut observe current retained receive receiveAfter refresh
  phgrJobs validate nominate cancel configure install rewind setAuthorization close modernError
  modernError_category modernError_rejection modernError_quota historicalError_rejection
  statusError_noRejection)

/-- The selected experimental runtime, with the concrete Action verifier fixed
in its type. This import is explicitly experimental and opts in to the
legacy-format formal verifier. -/
abbrev Handle := NU8Core.Handle Zcash.Validation.Historical.Ironwood.LocalDecision.check

abbrev CheckedCut := NU8Core.CheckedCut Zcash.Validation.Historical.Ironwood.LocalDecision.check

/-- Check the original genesis under the selected authority before any
candidate can be received. No verifier callback is supplied by the caller. -/
def openGenesis (c : Config) (raw : ByteArray) : IO (Except Error Handle) :=
  NU8Core.openGenesis Zcash.Validation.Historical.Ironwood.LocalDecision.check c raw

end Zcash.Validator.NU8
